{-# OPTIONS --safe --without-K #-}

-- A computation's head can depend on the local argument. Restrict
-- to the subcontext on which the cap has the chosen head, then fill
-- each reply branch there. Different inputs never have to agree.
module Cartesian.Branch where

open import Foundation
open import Cartesian.Faces using (var; bound)
open import Cartesian.Uniform
open import Cartesian.Filling using (Box)
open import Cartesian.Container
open import Cartesian.Context
open import Cartesian.Dependent using (Family; Fib; push)
open import PathRules using (Rules; module Derived)
open Box

module Layer (R : Rules) (C : Container) {X i} {A : Line X i} (law : Laws A)
             (D : Transport A) {j} (F : Shape C → Family A j) where
  open Over D
  open Lift C using (Value; read; read-map; assemble)
  open Derived R using (funext)

  node : Family A j
  Fib node w t x = Value (λ s → Fib (F s) w t x)
  push node f e p (s , k) = s , push (F s) f e p ∘ k

  module Split {J r φ} (b : Data node J r φ) where
    tag : ∀ a → In J a → Shape C
    tag a h = fst (cap (at-point b a h))

    selected : Shape C → Scope A
    In (selected s) a = Σ (In J a) λ h → tag a h ≡ s
    keep-in (selected s) f (h , e) =
      keep-in J f h , trans (sym (cong fst (cap-res b f h (keep-in J f h)))) e

    at-wall : ∀ {s} a (h : In (selected s) a) t p → fst (wall (at-point b a (fst h)) t p) ≡ s
    at-wall a (h , e) t p =
      trans (sym (each t)) (trans (each (start r (cube a)))
        (trans (cong fst (attach (at-point b a h) p)) e))
      where
        module W = Fresh R law a
        h′ = keep-in J W.up h
        z = var (bound tt)
        larger = wall (at-point b W.b h′) z (extend φ (cube a) p)
        each : ∀ u → fst larger ≡ fst (wall (at-point b a h) u p)
        each u = cong fst (side-res b (W.down u) h′ h {z} refl (extend φ (cube a) p) p)

    leaf : ∀ s → Pos C s → Data (F s) (selected s) r φ
    cap (at-point (leaf s l) a (h , e)) = read (cap (at-point b a h)) e l
    wall (at-point (leaf s l) a h) t p =
      read (wall (at-point b a (fst h)) t p) (at-wall a h t p) l
    attach (at-point (leaf s l) a h) p = read-map (λ _ → id) _ _
      (attach (at-point b a (fst h)) p) (at-wall a h _ p) (snd h) l
    agree (at-point (leaf s l) a h) t p q = read-map (λ _ → id) _ _
      (agree (at-point b a (fst h)) t p q) (at-wall a h t p) (at-wall a h t q) l
    cap-res (leaf s l) f h k =
      read-map (λ v → act-on (F v) f (at-source (map-w f) r)) _ _
        (cap-res b f (fst h) (fst k)) (snd h) (snd k) l
    side-res (leaf s l) {a} {c} f h k {t} {u} e p q =
      read-map (λ v → act-on (F v) f e) _ _
        (side-res b f (fst h) (fst k) e p q) (at-wall a h t p) (at-wall c k u q) l

  module Build (K : ∀ s → Filling (F s)) where
    module On {J r φ} (b : Data node J r φ) where
      open Split b

      parts : ∀ s a → In (selected s) a → ∀ t → Pos C s → Val (F s) a t
      parts s a h t l = answer (K s) (leaf s l) a h t

      build : ∀ a → In J a → ∀ t → Val node a t
      build a h t = tag a h , parts (tag a h) a (h , refl) t

      pack : ∀ s a (h : In (selected s) a) t → (s , parts s a h t) ≡ build a (fst h) t
      pack _ a (h , refl) t = refl

      move-node : ∀ {a c} (f : Step a c) h k {t u} (e : Hits f t u) →
                  act-on node f e (build a h t) ≡ build c k u
      move-node {a} {c} f h k {t} {u} e = trans
        (cong (s ,_) (funext λ l → moves (K s) (leaf s l) f (h , refl) (k , align) e))
        (pack s c (k , align) u)
        where
          s = tag a h
          align = sym (cong fst (cap-res b f h k))

    fill-node : Filling node
    answer fill-node b = On.build b
    at-base fill-node b a h = assemble R _ _ refl
      (λ l → at-base (K _) (Split.leaf b _ l) a (h , refl))
    at-side fill-node b a h t p = assemble R _ _ (Split.at-wall b a (h , refl) t p)
      (λ l → at-side (K _) (Split.leaf b _ l) a (h , refl) t p)
    moves fill-node b = On.move-node b

module ChangeLayer (R : Rules) (C : Container)
       {X Y i k} {A : Line X i} {A′ : Line Y k} (law : Laws A) (law′ : Laws A′)
       (D : Transport A) (D′ : Transport A′) {d : Index X Y} (σ : Shift {A = A} {A′ = A′} d)
       {j l} {F : Shape C → Family A j} {G : Shape C → Family A′ l}
       (g : ∀ s → Compare.Action D D′ σ (F s) (G s)) where
  open Compare D D′ σ
  open Lift C using (read-map)
  open Derived R using (funext)
  module M = Layer R C law D F
  module N = Layer R C law′ D′ G

  action : Action M.node N.node
  action a e (s , k) = s , g s a e ∘ k

  module Related {J J′ r φ} {b : U.Data M.node J r φ}
                 {c : V.Data N.node J′ (coord d r) (extent d φ)} (m : Match action b c) where
    module L = M.Split b
    module H = N.Split c

    choose : ∀ s a → In (H.selected s) a → In (L.selected s) (input σ a)
    choose s a (h , e) = include m a h , trans (cong fst (bottom m a h)) e

    leaves : ∀ s p → Match (g s) (L.leaf s p) (H.leaf s p)
    include (leaves s p) = choose s
    bottom (leaves s p) a h = read-map (λ v → g v a (source d r (cube a))) _ _
      (bottom m a (fst h)) (snd (choose s a h)) (snd h) p
    side (leaves s p) a h {t} {u} e x y = read-map (λ v → g v a e) _ _
      (side m a (fst h) e x y) (L.at-wall (input σ a) (choose s a h) t x) (H.at-wall a h u y) p

  preserves : ∀ {K : ∀ s → U.Filling (F s)} {L : ∀ s → V.Filling (G s)} →
              (∀ s → Preserved (g s) (K s) (L s)) →
              Preserved action (M.Build.fill-node K) (N.Build.fill-node L)
  preserves {K} {L} law-map {b = b} {c} m a h {t} {u} e = trans
    (cong (action a e) (sym (M.Build.On.pack K b s (input σ a) (P.choose s a (h , refl)) t)))
    (cong (s ,_) (funext λ p → law-map s (P.leaves s p) a (h , refl) e))
    where
      module P = Related m
      s = N.Split.tag c a h
