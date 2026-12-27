{-# OPTIONS --safe --without-K #-}

-- Form the dependent function *inside* the space-valued family.
-- No extensionality principle for arbitrary external actions.
module Cartesian.InternalArrow where

open import Foundation hiding (map)
open import Cartesian.Faces using (Dim; end; var; act-dim)
open import Cartesian.Filling using (Box)
open import Cartesian.Uniform
open import Cartesian.Container using (IsSet)
open import Cartesian.Singular using (module Cubes)
open import Cartesian.FamilySpace using (module Space)
open import Cartesian.Guarded using (cut; module Model)
open import Cartesian.TraceLimit using (module Trees)
open import PathRules using (Rules; module Derived)
open import Task.Tree using (Signature; Command)
open Box

module Internal (R : Rules) (S : Signature) (commands : IsSet (Command S))
                {k} (I : Set k) (ends : Bool → I) (shrink : ∀ s → ends false ≡ s) where
  open Space R I ends shrink
  open Cubes R I ends shrink using (Shape; specialize)
  open Trees R S commands using (Program; View; module T; module Map)
  open Derived R using (funext)
  private
    variable
      i j : Level
      X : Set

  -- The level is just the join of the levels of the two types.
  -- Program is Runtime.Trace at a dummy point, not a total tree.
  Arrow : (A : Context X → Set i) → (∀ a → A a → Set j) → Context X → Set (i ⊔ j)
  Arrow A B a = (x : A a) → Program (B a x)

  -- Pure transport only maps returns. Equality of traces here uses
  -- the lifting theorem for the truncations, not proof irrelevance.
  private
    open Model R S commands using (done; delay; request)
    identity-step : ∀ {i} {U : Set i} n (v : View U n) → Map.go (id {A = U}) n v ≡ v
    identity-step zero cut = refl
    identity-step (suc n) (done , g) = refl
    identity-step (suc n) (delay , g) = cong (delay ,_) (funext λ h → identity-step n (g h))
    identity-step (suc n) (request c , g) = cong (request c ,_) (funext λ h → identity-step n (g h))

  transport-program : ∀ {i j} {U : Set i} (F : U → Set j) {a b} (q : a ≡ b) (z : Program (F a)) →
                      subst (λ x → Program (F x)) q z ≡ Map.lift (subst F q) z
  transport-program F {a} refl z = sym (T.Equality.ext (F a) λ n →
    identity-step n (T.observe z n))

  module For {X i j} (A : Context X → Set i) (B : ∀ a → A a → Set j) where
    code : Universe.Code (i ⊔ j) X
    code = Universe.classify (i ⊔ j) (Arrow A B)

    decode-code : Universe.realize (i ⊔ j) code ≡ Arrow A B
    decode-code = refl

    module Domain = Family A
    module Result = Family (Arrow A B)
    open Result public using (line; laws; whole; determined; restriction-iso)

    module Again {Y} (δ : X → Dim Y) where
      module Pδ = Reindex (Arrow A B) δ
      module Codes = Universe.PullCode (i ⊔ j) δ
      code-change : Codes.restrict-code code ≡
                    Universe.classify (i ⊔ j) (Arrow (A ∘ change δ) (λ a → B (change δ a)))
      code-change = Codes.stable (Arrow A B)
      open Pδ public using (map; square; uniform; substitute; new-wall; module Tubes)
      -- This is a fresh dependent arrow on the two substituted families.
      recomputed : Kan (Family.line (Arrow (A ∘ change δ) (λ a → B (change δ a))))
      recomputed = Pδ.N.whole

    call : ∀ w t → El line w t → (x : El Domain.line w t) →
           (p : Shape (Names w)) → Program (B (local w t p) (x p))
    call w t g x p = g p (x p)

    -- The path in the total argument space matters. No comparison
    -- is chosen just from the two endpoints in the result type.
    total : ∀ {a b} (q : a ≡ b) x →
            _≡_ {A = Σ (Context X) A} (a , x) (b , subst A q x)
    total refl x = refl

    Return : Σ (Context X) A → Set j
    Return z = Program (B (fst z) (snd z))

    follows : ∀ {a b} (q : a ≡ b) (g : Arrow A B a) x →
              subst (Arrow A B) q g (subst A q x) ≡ subst Return (total q x) (g x)
    follows refl g x = refl

    natural-call : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u)
                   (g : El line w t) (x : El Domain.line w t) p →
                   let r = specialize (ren f) p
                       q = path (local w t r) (local v u p)
                   in call v u (res line f {t} e g) (res Domain.line f {t} e x) p ≡
                      subst Return (total q (x r)) (call w t g x r)
    natural-call {w} {v} f {t} {u} e g x p =
      let r = specialize (ren f) p in
      follows (path (local w t r) (local v u p)) (g r) (x r)

    -- Apply the filled function at ANY target value. This computes
    -- backwards transport of the argument, followed by forwards
    -- transport of the protected result and the endpoint correction.
    private
      undo : ∀ {a b} (q : a ≡ b) y → subst A q (subst A (sym q) y) ≡ y
      undo refl y = refl

      compute : ∀ {a b} (q : a ≡ b) g y →
                let x = subst A (sym q) y in
                subst (Arrow A B) q g y ≡
                subst (λ z → Program (B b z)) (undo q y) (subst Return (total q x) (g x))
      compute refl g y = refl

    apply-fill : ∀ {r φ} (b : Tube line r φ) w t p y →
                 let s = start r w
                     q = path (local w s p) (local w t p)
                     x = subst A (sym q) y
                 in fill (whole b) w t p y ≡
                    subst (λ z → Program (B (local w t p) z)) (undo q y)
                      (subst Return (total q x) (cap (box b w) p x))
    apply-fill {r} b w t p y = compute (path (local w (start r w) p) (local w t p)) (cap (box b w) p) y

  -- This interpretation still contains infinite silent computations.
  private
    silent : ∀ n → View ⊥ n
    silent zero = cut
    silent (suc n) = delay , λ _ → silent n

    shorter : ∀ n → T.drop ⊥ n {generic} {end false} {tt} (silent (suc n)) ≡ silent n
    shorter zero = refl
    shorter (suc n) = cong (delay ,_) (funext λ _ → shorter n)

  private module Silent = T ⊥
  diverge : Program ⊥
  Silent.observe diverge = silent
  Silent.truncate diverge = shorter

  no-force : (∀ (U : Set) → Program U → U) → ⊥
  no-force force = force ⊥ diverge
