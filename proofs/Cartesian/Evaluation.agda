{-# OPTIONS --safe --without-K #-}

-- The two models of directed change have different function and
-- universe objects. Once local application and its restriction law
-- have been proved, the Cartesian calculation is the same.
module Cartesian.Evaluation where

open import Foundation
open import Cartesian.Directed
open import Cartesian.Strings using (Base)
open import Cartesian.Faces using (act-dim)
open import Cartesian.Filling using (Box)
open import Cartesian.Uniform
open import Cartesian.Container using (IsSet)
open import Cartesian.Singular using (module Cubes)
open import Cartesian.FamilySpace using (module Space)
open import Cartesian.Traces using (module Trees)
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules)
open Box

module Evaluate (R : Rules) (S : Signature) (commands : IsSet (Command S))
                {a b k} (C : Base a b) (I : Set k) (ends : Bool → I)
                (shrink : ∀ s → ends false ≡ s) where
  open Base C using (Point; Hom)
  open Space R I ends shrink using (Context; path; local)
  open Cubes R I ends shrink using (Shape; specialize)
  open Trees R S commands using (Program; module Map; map-unit)
  open Model R I ends shrink C using (module Realize)
  private
    variable
      c d : Point

  module Given {X i j l} (J : Chart C X) (A : Diagram C (Context X) i)
               (B : ∀ c θ → Val A c θ → Set j)
               (push : ∀ {c d} (u : Hom c d) θ x → B c θ x → B d θ (send A u θ x))
               (P : Diagram C (Context X) l)
               (invoke : ∀ c θ → Val P c θ → ∀ x → Program (B c θ x))
               (moves : ∀ {c d} (u : Hom c d) θ g x →
                        invoke d θ (send P u θ g) (send A u θ x) ≡ Map.lift (push u θ x) (invoke c θ g x)) where
    module Domain = Realize J A
    module Result = Realize J P
    open Result public using (object; laws; whole; determined)

    Payload : ∀ c → Σ (Context X) (Val A c) → Set j
    Payload c (θ , x) = B c θ x

    call : ∀ w t → El object w t → (x : El Domain.object w t) →
           (p : Shape (Names w)) → Program (B (site J w) (local w t p) (x p))
    call w t g x p = invoke (site J w) (local w t p) (g p) (x p)

    query : ∀ (u : Hom c d) θ → Val P c θ → ∀ x → Program (B d θ x)
    query {d = d} u θ g x = invoke d θ (send P u θ g) x

    private
      forward : ∀ c {s t} (q : s ≡ t) (x : Val A c s) →
                _≡_ {A = Σ (Context X) (Val A c)} (s , x) (t , subst (Val A c) q x)
      forward c refl x = refl

      backward : ∀ c {s t} (q : s ≡ t) (y : Val A c t) →
                 _≡_ {A = Σ (Context X) (Val A c)} (s , subst (Val A c) (sym q) y) (t , y)
      backward c refl y = refl

      follows : ∀ {s t} (q : s ≡ t) (u : Hom c d) (g : Val P c s) x →
        let y = subst (Val A c) q x
            f = push u t y ∘ subst (Payload c) (forward c q x)
        in query u t (subst (Val P c) q g) (send A u t y) ≡ Map.lift f (invoke c s g x)
      follows {s = s} refl u g x = moves u s g x

      compute : ∀ {s t} (q : s ≡ t) (u : Hom c d) (g : Val P c s) y →
        let x = subst (Val A d) (sym q) y
        in query u t (subst (Val P c) q g) y ≡
           Map.lift (subst (Payload d) (backward d q y)) (query u s g x)
      compute {s = s} refl u g y = sym (map-unit (query u s g y))

    natural-call : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u)
                   (g : El object w t) (x : El Domain.object w t) p →
      let r = specialize (ren f) p
          q = path (local w t r) (local v u p)
          c = site J w
          y = subst (Val A c) q (x r)
          h = push (step J f) (local v u p) y ∘ subst (Payload c) (forward c q (x r))
      in call v u (res object f {t} e g) (res Domain.object f {t} e x) p ≡
         Map.lift h (call w t g x r)
    natural-call {w} {v} f {t} {u} e g x p =
      let r = specialize (ren f) p in
      follows (path (local w t r) (local v u p)) (step J f) (g r) (x r)

    -- At any later site, for ANY argument there. Only the internal
    -- path is traversed backwards. No inverse to the route is needed.
    apply-fill : ∀ {r φ} (b : Tube object r φ) w t p {d} (u : Hom (site J w) d) y →
      let s = local w (start r w) p
          h = local w t p
          q = path s h
          x = subst (Val A d) (sym q) y
      in query u h (fill (whole b) w t p) y ≡
         Map.lift (subst (Payload d) (backward d q y)) (query u s (cap (box b w) p) x)
    apply-fill {r} b w t p u y =
      compute (path (local w (start r w) p) (local w t p)) u (cap (box b w) p) y
