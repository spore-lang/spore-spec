{-# OPTIONS --safe --without-K --two-level #-}

module Cartesian.Checking where

open import Foundation
open import Cartesian.Faces
open import Cartesian.Extension

private
  variable
    i j : Level
    I Δ V X Y L K : Set

-- Shape is quantified over every world, including the fresh diagram.
-- A proof at the two endpoints alone is insufficient.
Covers : (L → Face X) → (K → Face X) → Set₁
Covers {L = L} {X = X} source target =
  ∀ {V} k (σ : X → Dim V) → Holds (target k) σ → Σ L (λ l → Holds (source l) σ)

fresh : (p : Face (I +ᵈ X)) (σ : X → Dim V) → Holds (project p) σ → Holds p (lift σ)
fresh (const true) σ p = p
fresh (const false) σ ()
fresh (at (bound i) b) σ ()
fresh (at (free x) b) σ e = cong embed e
fresh (meet p q) σ (a , b) = fresh p σ a , fresh q σ b
fresh (join p q) σ (inl a) = inl (fresh p σ a)
fresh (join p q) σ (inr b) = inr (fresh q σ b)

preserved : {f : L → Face (I +ᵈ X)} {g : K → Face (I +ᵈ X)} →
            Covers f g → Covers (project ∘ f) (project ∘ g)
preserved {f = f} {g} cover k σ h with cover k (lift σ) (fresh (g k) σ h)
... | l , p = l , generalize (f l) σ p

module Change {Δ X V : Set} {A : Family Δ X V i} {B : Family Δ X V j}
              (source : Boundary L A) (target : Boundary K B)
              (coerce : ∀ ρ σ → A ρ σ → B ρ σ) where

  -- A conversion of one term must meet every target wall in its
  -- restricted fibre, after applying the chosen view conversion.
  Fits : Ext source → Set _
  Fits t = ∀ k ρ σ p → coerce ρ σ (apply t ρ σ) ≡ side target k ρ σ p

  check : (t : Ext source) → Fits t → Ext target
  check t ok = intro (λ ρ σ → coerce ρ σ (apply t ρ σ)) ok

  -- For a conversion of the types themselves we can discharge these
  -- obligations uniformly by checking coverage and common walls.
  Common : Set _
  Common = ∀ l k ρ σ p q → coerce ρ σ (side source l ρ σ p) ≡ side target k ρ σ q

  uniform : Covers (face source) (face target) → Common → (t : Ext source) → Fits t
  uniform cover agree t k ρ σ p with cover k σ p
  ... | l , q = trans (cong (coerce ρ σ) (boundary t l ρ σ q)) (agree l k ρ σ q p)

  natural : (t : Ext source) (ok : Fits t) (τ : Δ → Dim Y) →
            ∀ ρ σ → apply (weaken τ (check t ok)) ρ σ ≡
                    coerce (ρ · τ) σ (apply (weaken τ t) ρ σ)
  natural t ok τ ρ σ = refl

-- Even universal success on values does not entail equality of shapes.
module UnitWalls where
  fibre : Family ⊤ ⊤ ⊤ lzero
  fibre _ _ = ⊤

  empty full : Boundary ⊤ fibre
  empty = walls (λ _ → const false) (λ _ _ _ ())
  full = walls (λ _ → const true) (λ _ _ _ _ → tt)

  module Adapt = Change empty full (λ _ _ → id)

  any : (t : Ext empty) → Ext full
  any t = Adapt.check t (λ _ _ _ _ → refl)

  different : Covers (face empty) (face full) → ⊥
  different incl = snd (incl tt var tt)
