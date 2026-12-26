{-# OPTIONS --safe --without-K #-}

module Cartesian.Faces where

open import Foundation
open import CartesianFaces public renaming (_⊎_ to _+ᵈ_)

private
  variable
    I X Y Z V : Set

infixr 8 _·_
act-dim : (X → Dim Y) → Dim X → Dim Y
act-dim σ (end b) = end b
act-dim σ (var x) = σ x

_·_ : (Y → Dim Z) → (X → Dim Y) → X → Dim Z
τ · σ = act-dim τ ∘ σ

act-assoc : (τ : Y → Dim Z) (σ : X → Dim Y) (r : Dim X) →
            act-dim τ (act-dim σ r) ≡ act-dim (τ · σ) r
act-assoc τ σ (end b) = refl
act-assoc τ σ (var x) = refl

act-test : (τ : X → Dim Y) (r : Dim X) (b : Bool) →
           act τ (test r b) ≡ test (act-dim τ r) b
act-test τ (end false) false = refl
act-test τ (end false) true = refl
act-test τ (end true) false = refl
act-test τ (end true) true = refl
act-test τ (var x) b = refl

act-compose : (τ : Y → Dim Z) (σ : X → Dim Y) (φ : Face X) →
              act τ (act σ φ) ≡ act (τ · σ) φ
act-compose τ σ (const b) = refl
act-compose τ σ (at x b) = act-test τ (σ x) b
act-compose τ σ (meet p q) = cong₂ meet (act-compose τ σ p) (act-compose τ σ q)
act-compose τ σ (join p q) = cong₂ join (act-compose τ σ p) (act-compose τ σ q)

act-id : (φ : Face X) → act var φ ≡ φ
act-id (const b) = refl
act-id (at x b) = refl
act-id (meet p q) = cong₂ meet (act-id p) (act-id q)
act-id (join p q) = cong₂ join (act-id p) (act-id q)

-- Generic worlds are essential. A dimension is allowed to remain free.
-- In that case the disjunction of the two endpoints does not cover it.
Holds : Face X → (X → Dim V) → Set
Holds (const true) σ = ⊤
Holds (const false) σ = ⊥
Holds (at x b) σ = σ x ≡ end b
Holds (meet p q) σ = Holds p σ × Holds q σ
Holds (join p q) σ = Holds p σ ⊎ Holds q σ

merge : (I → Dim V) → (X → Dim V) → I +ᵈ X → Dim V
merge ρ σ (bound i) = ρ i
merge ρ σ (free x) = σ x

-- Projection discards precisely the constraints that would require
-- knowing a bound coordinate. Any actual prefix therefore suffices.
instantiate : (φ : Face (I +ᵈ X)) (ρ : I → Dim V) (σ : X → Dim V) →
              Holds (project φ) σ → Holds φ (merge ρ σ)
instantiate (const true) ρ σ h = h
instantiate (const false) ρ σ ()
instantiate (at (bound i) b) ρ σ ()
instantiate (at (free x) b) ρ σ h = h
instantiate (meet p q) ρ σ (u , v) = instantiate p ρ σ u , instantiate q ρ σ v
instantiate (join p q) ρ σ (inl h) = inl (instantiate p ρ σ h)
instantiate (join p q) ρ σ (inr h) = inr (instantiate q ρ σ h)

unembed : {r : Dim V} {b : Bool} → embed {I} r ≡ end b → r ≡ end b
unembed {V = V} {I = I} {r} p = trans (sym (left r)) (cong lower p)
  where
    lower : Dim (I +ᵈ V) → Dim V
    lower = act-dim (merge (λ _ → end false) var)

    left : ∀ d → lower (embed d) ≡ d
    left (end _) = refl
    left (var _) = refl

-- Conversely, every constraint valid for a fresh prefix survives.
generalize : (φ : Face (I +ᵈ X)) (σ : X → Dim V) →
             Holds φ (lift σ) → Holds (project φ) σ
generalize (const true) σ h = h
generalize (const false) σ ()
generalize (at (bound i) b) σ ()
generalize (at (free x) b) σ h = unembed {r = σ x} h
generalize (meet p q) σ (u , v) = generalize p σ u , generalize q σ v
generalize (join p q) σ (inl h) = inl (generalize p σ h)
generalize (join p q) σ (inr h) = inr (generalize q σ h)

-- The syntax of a kernel diagonal is deliberately separate from Face.
data Cof (X : Set) : Set where
  surface : Face X → Cof X
  diagonal : Dim X → Dim X → Cof X
  both either : Cof X → Cof X → Cof X

restrict : (X → Dim Y) → Cof X → Cof Y
restrict σ (surface φ) = surface (act σ φ)
restrict σ (diagonal r s) = diagonal (act-dim σ r) (act-dim σ s)
restrict σ (both φ ψ) = both (restrict σ φ) (restrict σ ψ)
restrict σ (either φ ψ) = either (restrict σ φ) (restrict σ ψ)

restrict-compose : (τ : Y → Dim Z) (σ : X → Dim Y) (φ : Cof X) →
                   restrict τ (restrict σ φ) ≡ restrict (τ · σ) φ
restrict-compose τ σ (surface φ) = cong surface (act-compose τ σ φ)
restrict-compose τ σ (diagonal r s) = cong₂ diagonal (act-assoc τ σ r) (act-assoc τ σ s)
restrict-compose τ σ (both φ ψ) = cong₂ both (restrict-compose τ σ φ) (restrict-compose τ σ ψ)
restrict-compose τ σ (either φ ψ) = cong₂ either (restrict-compose τ σ φ) (restrict-compose τ σ ψ)

Active : Cof X → (X → Dim V) → Set
Active (surface φ) σ = Holds φ σ
Active (diagonal r s) σ = act-dim σ r ≡ act-dim σ s
Active (both φ ψ) σ = Active φ σ × Active ψ σ
Active (either φ ψ) σ = Active φ σ ⊎ Active ψ σ

-- A face restriction can be interpreted either before or after the
-- assignment. This uses both directions, since checking an intersection
-- requires transporting its assumptions into the original diagram.
test-in : (r : Dim X) (b : Bool) (ρ : X → Dim V) →
          act-dim ρ r ≡ end b → Holds (test r b) ρ
test-in (end false) false ρ _ = tt
test-in (end true) true ρ _ = tt
test-in (var x) b ρ h = h

test-out : (r : Dim X) (b : Bool) (ρ : X → Dim V) →
           Holds (test r b) ρ → act-dim ρ r ≡ end b
test-out (end false) false ρ _ = refl
test-out (end true) true ρ _ = refl
test-out (var x) b ρ h = h

restrict-in : (φ : Face X) (σ : X → Dim Y) (ρ : Y → Dim V) →
              Holds φ (ρ · σ) → Holds (act σ φ) ρ
restrict-in (const true) σ ρ h = h
restrict-in (const false) σ ρ ()
restrict-in (at x b) σ ρ h = test-in (σ x) b ρ h
restrict-in (meet p q) σ ρ (a , b) = restrict-in p σ ρ a , restrict-in q σ ρ b
restrict-in (join p q) σ ρ (inl a) = inl (restrict-in p σ ρ a)
restrict-in (join p q) σ ρ (inr a) = inr (restrict-in q σ ρ a)

restrict-out : (φ : Face X) (σ : X → Dim Y) (ρ : Y → Dim V) →
               Holds (act σ φ) ρ → Holds φ (ρ · σ)
restrict-out (const true) σ ρ h = h
restrict-out (const false) σ ρ ()
restrict-out (at x b) σ ρ h = test-out (σ x) b ρ h
restrict-out (meet p q) σ ρ (a , b) = restrict-out p σ ρ a , restrict-out q σ ρ b
restrict-out (join p q) σ ρ (inl a) = inl (restrict-out p σ ρ a)
restrict-out (join p q) σ ρ (inr a) = inr (restrict-out q σ ρ a)

-- Alignment of composition in Glue needs a face throughout a line.
-- Test a fresh variable, including when both endpoints satisfy the face.
Throughout : Cof (I +ᵈ X) → (X → Dim V) → Set
Throughout φ σ = Active φ (lift σ)

private
  replace : (ρ : I → Dim V) → Dim (I +ᵈ V) → Dim V
  replace ρ = act-dim (merge ρ var)

  specialize-dim : (ρ : I → Dim V) (σ : X → Dim V) (r : Dim (I +ᵈ X)) →
                   replace ρ (act-dim (lift σ) r) ≡ act-dim (merge ρ σ) r
  specialize-dim ρ σ (end b) = refl
  specialize-dim ρ σ (var (bound i)) = refl
  specialize-dim ρ σ (var (free x)) with σ x
  ... | end b = refl
  ... | var y = refl

at-coordinate : (φ : Cof (I +ᵈ X)) (ρ : I → Dim V) (σ : X → Dim V) →
                Throughout φ σ → Active φ (merge ρ σ)
at-coordinate (surface φ) ρ σ h = instantiate φ ρ σ (generalize φ σ h)
at-coordinate (diagonal r s) ρ σ h =
  trans (sym (specialize-dim ρ σ r)) (trans (cong (replace ρ) h) (specialize-dim ρ σ s))
at-coordinate (both φ ψ) ρ σ (p , q) = at-coordinate φ ρ σ p , at-coordinate ψ ρ σ q
at-coordinate (either φ ψ) ρ σ (inl p) = inl (at-coordinate φ ρ σ p)
at-coordinate (either φ ψ) ρ σ (inr q) = inr (at-coordinate ψ ρ σ q)

-- A wall on the two endpoints alone cannot be used for alignment.
ends-not-throughout : ¬ Throughout (surface both-ends) (var {X = NoVar})
ends-not-throughout (inl ())
ends-not-throughout (inr ())

-- A diagonal between free coordinates can become active even under
-- the binder. This must not require specializing the bound coordinate.
identified : (r : Dim V) →
             Throughout {I = ⊤} (diagonal (var (free false)) (var (free true))) (λ _ → r)
identified r = refl

equal-ends : (r : Dim X) (σ : X → Dim Y) →
             restrict σ (diagonal r r) ≡ diagonal (act-dim σ r) (act-dim σ r)
equal-ends r σ = refl

coe : ∀ {i} (A : Dim X → Set i) {r s} → r ≡ s → A r → A s
coe = subst

degenerate : ∀ {i} (A : Dim X → Set i) {r} (a : A r) → coe A refl a ≡ a
degenerate A a = refl
