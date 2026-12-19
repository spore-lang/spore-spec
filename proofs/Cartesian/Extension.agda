{-# OPTIONS --safe --without-K --two-level #-}

module Cartesian.Extension where

open import Foundation
open import Cartesian.Faces
import Syntax as S
import Model as M

private
  variable
    i g : Level
    Δ X Y I V L : Set

-- An outer environment and the formal block have different types.
-- The shape of the boundary cannot mention the outer environment.
Family : (Δ X V : Set) (i : Level) → Set (lsuc i)
Family Δ X V i = (Δ → Dim V) → (X → Dim V) → Set i

record Boundary (L : Set) (A : Family Δ X V i) : Set i where
  constructor walls
  field
    face : L → Face X
    side : (l : L) (ρ : Δ → Dim V) (σ : X → Dim V) → Holds (face l) σ → A ρ σ
open Boundary public

private
  variable
    A : Family Δ X V i

Body : Family Δ X V i → Set i
Body A = ∀ ρ σ → A ρ σ

Coherent : Boundary L A → Set _
Coherent w = ∀ l k ρ σ p q → side w l ρ σ p ≡ side w k ρ σ q

record Ext {A : Family Δ X V i} (w : Boundary L A) : Set i where
  constructor intro
  field
    apply : Body A
    boundary : ∀ l ρ σ p → apply ρ σ ≡ side w l ρ σ p
open Ext public

-- No priority between walls, even when both are active. This is a
-- necessary condition, not an inhabitance theorem for a given boundary.
compatible : {w : Boundary L A} → Ext w → Coherent w
compatible t l k ρ σ p q = trans (sym (boundary t l ρ σ p)) (boundary t k ρ σ q)

β : {w : Boundary L A} (t : Body A) (p : ∀ l ρ σ h → t ρ σ ≡ side w l ρ σ h) →
    ∀ ρ σ → apply (intro {w = w} t p) ρ σ ≡ t ρ σ
β t p ρ σ = refl

η : {w : Boundary L A} (t : Ext w) →
    intro {w = w} (λ ρ σ → apply t ρ σ) (boundary t) ≡ t
η t = refl

-- Substitute an arbitrary ambient diagram, without capture by the block.
reindex : (τ : Δ → Dim Y) → Family Δ X V i → Family Y X V i
reindex τ A ρ = A (ρ · τ)

pull : (τ : Δ → Dim Y) → (w : Boundary L A) → Boundary L (reindex τ A)
pull τ w = walls (face w) (λ l ρ → side w l (ρ · τ))

weaken : (τ : Δ → Dim Y) {w : Boundary L A} → Ext w → Ext (pull τ w)
weaken τ t = intro (λ ρ → apply t (ρ · τ)) (λ l ρ → boundary t l (ρ · τ))

intersection-stable : (τ : Δ → Dim Y) {w : Boundary L A} → Coherent w → Coherent (pull τ w)
intersection-stable τ h l k ρ = h l k (ρ · τ)

-- Use the original shape for projection. Types of sides still depend
-- on the selected coordinates, via the simultaneously substituted family.
module Prefix (θ : I → Dim Δ) {A : Family Δ (I +ᵈ X) V i} (w : Boundary L A) where
  residual : Family Δ X V i
  residual ρ σ = A ρ (merge (ρ · θ) σ)

  projected : Boundary L residual
  projected = walls (λ l → project (face w l)) λ l ρ σ h →
    side w l ρ (merge (ρ · θ) σ) (instantiate (face w l) (ρ · θ) σ h)

  compatible-prefix : Coherent w → Coherent projected
  compatible-prefix h l k ρ σ p q =
    h l k ρ (merge (ρ · θ) σ)
      (instantiate (face w l) (ρ · θ) σ p) (instantiate (face w k) (ρ · θ) σ q)

  partial : Ext w → Ext projected
  partial t = intro (λ ρ σ → apply t ρ (merge (ρ · θ) σ))
    λ l ρ σ h → boundary t l ρ (merge (ρ · θ) σ) (instantiate (face w l) (ρ · θ) σ h)

  grouped : (t : Ext w) → ∀ ρ σ → apply (partial t) ρ σ ≡ apply t ρ (merge (ρ · θ) σ)
  grouped t ρ σ = refl

  -- A face forgotten by the residual type still computes at full
  -- application if the concrete prefix makes it true.
  original : (t : Ext w) → ∀ l ρ σ p →
             apply (partial t) ρ σ ≡ side w l ρ (merge (ρ · θ) σ) p
  original t l ρ σ p = boundary t l ρ (merge (ρ · θ) σ) p

  stable-shape : (τ : Δ → Dim Y) (l : L) →
                 face (pull τ projected) l ≡ project (face (pull τ w) l)
  stable-shape τ l = refl

  stable-coordinate : (τ : Δ → Dim Y) (ρ : Y → Dim V) (x : I) →
                      ((ρ · τ) · θ) x ≡ (ρ · (τ · θ)) x
  stable-coordinate τ ρ x = sym (act-assoc ρ τ (θ x))

-- Source-level checks must produce judgmental equality at each corner.
-- Its semantic consequence follows by computation soundness. A term of
-- Id or Path is not accepted as a conversion certificate here.
module Corner {g i} {Γ : S.Ctx g} {T : S.Ty Γ i} (a b : S.Tm Γ T) where
  check : a S.≃ b → ∀ {d} {Ψ : S.Ctx d} (σ : S.Sub Ψ Γ) (ρ : M.Env Ψ) →
          M.sound (a S.⟨ σ ⟩) ρ ≡ M.sound (b S.⟨ σ ⟩) ρ
  check eq σ ρ = cong (λ f → f ρ) (M.computation (S.reindex eq σ))
