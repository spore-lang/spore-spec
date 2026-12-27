{-# OPTIONS --safe --without-K #-}

-- An inhabited probe domain. Its second input exists exactly
-- over the four corners. The displayed type has scoped filling
-- in this square, including along the new arguments.
module Cartesian.Corners where

open import Foundation
open import Cartesian.Faces using (Dim; end; var; Cof; act-dim; _·_)
open import Cartesian.Uniform
open import Cartesian.Filling using (Box)
open import Cartesian.Decision using (Decide; module Test)
open import Cartesian.Bits using (bits-set)
open import Cartesian.Context
open import Cartesian.Dependent using (Family; Fib; push)
open import Cartesian.Kripke using (carry)
open import Cartesian.ProbeTypes using (Code; family; module Model)
open import Cartesian.ProbeFamily using (module Display)
open import Cartesian.Palette using (Query; snap)
open import PathRules using (Rules; module Derived)
open Box

eq : Decide ⊤
eq _ _ = yes refl

Env = Bool → Dim ⊤

Closed : Dim ⊤ → Set
Closed (end _) = ⊤
Closed (var _) = ⊥

Allowed : Env → Bool → Set
Allowed _ false = ⊤
Allowed α true = ∀ x → Closed (α x)

domain : Code Env lzero
domain = Bool , Allowed

Token : Bool → Set
Token false = ⊥
Token true = ⊤

-- Only the second input can read marks. A return always has a
-- shared small type, and at that input a predicate at each probe.
data-at : family domain (lsuc lzero)
data-at = (λ _ → Set) , λ α x _ Y → Token x → Y → Set

module Proof (R : Rules) where
  open Derived R using (funext)
  open Model R eq using (at-probe; sub-probe; module Realize)
  module Dom = Realize domain
  module D = Display R eq domain data-at
  A = Dom.object
  B = D.returns

  kan : Kan A
  kan = Dom.automatic bits-set

  old : ∀ w t → El A w t
  old w t = false , λ _ → tt

  vertex : Bool → Bool → World Bool
  vertex x y = world ⊤ λ { false → end x ; true → end y }

  new : ∀ x y t → El A (vertex x y) t
  new x y t = true , λ ρ → λ { false → tt ; true → tt }

  private
    free : Query generic
    free _ = var tt

    only-old : ∀ t (a : El A generic t) → fst a ≡ false
    only-old t (false , _) = refl
    only-old t (true , h) = abort (h free false)

  no-origin : ∀ w t (a : El A w t) → fst a ≡ true → ∀ x →
              ¬ (res A (to w) {end false} refl x ≡ a)
  no-origin w t a e x p = absurd (trans (sym (only-old (end false) x)) (trans (cong fst p) e))
    where
      absurd : false ≡ true → ⊥
      absurd ()

  transport : Transport A
  travel transport a t = arg a
  returns transport a = refl
  across transport f e = value f
  triangle transport f = right (value f)
    where
      right : ∀ {V : Set} {u v : V} (p : u ≡ v) → trans p refl ≡ p
      right refl = refl

  module O = Over transport

  -- A corner assignment sends every base name to an endpoint.
  -- Therefore any later active face was already active there.
  Here : Point A → Set
  Here a = fst (arg a) ≡ true

  private
    closed : ∀ a → Here a → ∀ x → Closed (act-dim (λ _ → var tt) (env (cube a) x))
    closed a p = subst (Allowed (at-probe (cube a) (λ _ → var tt))) p (snd (arg a) (λ _ → var tt))

    return-map : ∀ a → Here a → ∀ {v} → cube a ⇒ v → v ⇒ cube a
    return-map a h {v} f = move (λ _ → end false) λ x → pinned (env (cube a) x) (closed a h x) (base f x)
      where
        pinned : ∀ d → Closed (act-dim (λ _ → var tt) d) → ∀ {b} → act-dim (ren f) d ≡ b →
               act-dim (λ (_ : Names v) → end false) b ≡ d
        pinned (end _) _ refl = refl
        pinned (var _) ()

    enabled : ∀ a φ → Dec (Here a × Side φ (cube a))
    enabled (point w t (false , _)) φ = no (λ { (() , _) })
    enabled a@(point w t (true , _)) φ with Test.active? eq φ (at-probe w (λ _ → var tt))
    ... | yes p = yes (refl , carry (return-map a refl f) φ p)
      where
        f : w ⇒ world ⊤ (at-probe w (λ _ → var tt))
        f = move (λ _ → var tt) (λ _ → refl)
    ... | no n = no (λ h → n (carry f φ (snd h)))
      where
        f : w ⇒ world ⊤ (at-probe w (λ _ → var tt))
        f = move (λ _ → var tt) (λ _ → refl)

    present : ∀ {a b} → Step {A = A} a b → Here a ≡ Here b
    present f = cong (λ x → x ≡ true) (cong fst (value f))

    unchanged : ∀ {a b} (f : Step {A = A} a b) {t u} (e : Hits f t u) x →
                fst (O.act-on B f {t} e x) ≡ fst x
    unchanged {point _ _ _} {point _ _ _} (step _ _ refl) e x = refl

    same-action : ∀ {a b} (f : Step {A = A} a b) {t u s l} (e : Hits f t u) (k : Hits f s l) x →
                  O.act-on B f {t} e x ≡ O.act-on B f {s} k x
    same-action {point _ _ _} {point _ _ _} (step _ _ refl) e k x = refl

    -- Away from a corner the only observable information is
    -- the shared small type. The other functions have empty input.
    unique : ∀ a → ¬ Here a → ∀ t (x y : O.Val B a t) → fst x ≡ fst y → x ≡ y
    unique (point _ _ (false , _)) _ t (Z , f) (.Z , g) refl =
      cong (Z ,_) (funext λ _ → funext λ ())
    unique (point _ _ (true , _)) n t x y e = abort (n refl)

  module Given {J r φ} (d : O.Data B J r φ) where
    box-at = O.at-point d

    private
      module On (a : Point A) (h : In J a) (p : Side φ (cube a)) where
        module FreshAt = Fresh R Dom.laws a
        more = FreshAt.b
        scope = keep-in J FreshAt.up h
        side = extend φ (cube a) p
        axis : DimAt more
        axis = var (Cartesian.Faces.bound tt)
        same-tag : ∀ t → fst (wall (box-at more scope) axis side) ≡ fst (wall (box-at a h) t p)
        same-tag t = trans (sym (unchanged (FreshAt.down t) {axis} refl _))
          (cong fst (O.side-res d (FreshAt.down t) scope h {axis} refl side p))

        compare : ∀ t → fst (cap (box-at a h)) ≡ fst (wall (box-at a h) t p)
        compare t = trans (sym (cong fst (attach (box-at a h) p)))
          (trans (sym (same-tag (start r (cube a)))) (same-tag t))

    answer : ∀ a → In J a → ∀ t → O.Val B a t
    answer a h t with enabled a φ
    ... | yes (_ , p) = wall (box-at a h) t p
    ... | no _ = cap (box-at a h)

    at-base : ∀ a h → answer a h (start r (cube a)) ≡ cap (box-at a h)
    at-base a h with enabled a φ
    ... | yes (_ , p) = attach (box-at a h) p
    ... | no _ = refl

    at-side : ∀ a h t p → answer a h t ≡ wall (box-at a h) t p
    at-side a h t p with enabled a φ
    ... | yes (_ , q) = agree (box-at a h) t q p
    ... | no n = unique a (λ y → n (y , p)) t _ _ (On.compare a h p t)

    moves : ∀ {a b} (f : Step a b) h k {t u} (e : Hits f t u) →
            O.act-on B f {t} e (answer a h t) ≡ answer b k u
    moves {a} {b} f h k {t} e with enabled a φ | enabled b φ
    ... | yes (_ , p) | yes (_ , q) = O.side-res d f h k {t} e p q
    ... | yes (x , p) | no n = abort (n (cast (present f) x , carry (map-w f) φ p))
    ... | no n | yes (y , q) =
      let x = cast (sym (present f)) y in abort (n (x , carry (return-map a x (map-w f)) φ q))
    ... | no _ | no _ = trans (same-action f {t} {s = start r (cube a)} e
                                      (at-source (map-w f) r) (cap (box-at a h))) (O.cap-res d f h k)

  scoped : O.Filling B
  O.answer scoped = Given.answer
  O.at-base scoped = Given.at-base
  O.at-side scoped = Given.at-side
  O.moves scoped = Given.moves
