{-# OPTIONS --safe --without-K #-}

module Inference.Opacity where

open import Foundation
open import Inference.Principal
open import Inference.Substitution

-- Slots are already resolved. A private helper may occur in a body even
-- though its name cannot be written by the client.
record Policy : Set where
  field
    owner : ℕ → ℕ
    opened : ℕ → Bool

open Policy

Allows : Policy → ℕ → ℕ → Set
Allows p client i = (owner p i ≡ client) ⊎ (opened p i ≡ true)

local : Policy → ℕ → Definitions → Definitions
local p client δ i t = Allows p client i × δ i t

private
  variable
    p : Policy
    client i j : ℕ
    δ ε : Definitions
    t u : Term
    Γ : List Type
    A : Type

within : δ i t → local p (owner p i) δ ⊩ var i ↝ t
within eq = delta (inl refl , eq)

no-unfold : ¬ (owner p i ≡ client) → ¬ (opened p i ≡ true) → ¬ (local p client δ ⊩ var i ↝ t)
no-unfold different _ (delta (inl same , _)) = different same
no-unfold _ closed (delta (inr allowed , _)) = closed allowed

-- Opening an alias does not switch the client to the alias's module.
one-hop : opened p i ≡ true → δ i (var j) →
          ¬ (owner p j ≡ client) → ¬ (opened p j ≡ true) →
          (local p client δ ⊩ var i ↝ var j) × (∀ {u} → ¬ (local p client δ ⊩ var j ↝ u))
one-hop allowed eq different closed = delta (inr allowed , eq) , no-unfold different closed

local-preservation : Checked Γ δ → Γ ⊢ t ∶ A → Steps (local p client δ) t u → Γ ⊢ u ∶ A
local-preservation checked typed steps = preserves-type (λ i eq → checked i (snd eq)) typed steps

infix 3 _⊆_
_⊆_ : Definitions → Definitions → Set
δ ⊆ ε = ∀ {i t} → δ i t → ε i t

private
  lift-equations : δ ⊆ ε → Shift δ ⊆ Shift ε
  lift-equations include (old eq) = old (include eq)

  replay : δ ⊆ ε → δ ⊩ t ↝ u → ε ⊩ t ↝ u
  replay include beta = beta
  replay include (delta eq) = delta (include eq)
  replay include project₁ = project₁
  replay include project₂ = project₂
  replay include expand = expand
  replay include (body s) = body (replay (lift-equations include) s)
  replay include (operand s) = operand (replay include s)
  replay include (operator s) = operator (replay include s)
  replay include (component₁ s) = component₁ (replay include s)
  replay include (component₂ s) = component₂ (replay include s)
  replay include (inside₁ s) = inside₁ (replay include s)
  replay include (inside₂ s) = inside₂ (replay include s)

-- The implementations of closed foreign slots may change arbitrarily.
replace-imports : (∀ {i t} → Allows p client i → δ i t → ε i t) →
                  Steps (local p client δ) t u → Steps (local p client ε) t u
replace-imports keep done = done
replace-imports keep (step s ss) =
  step (replay (λ { (allowed , eq) → allowed , keep allowed eq }) s) (replace-imports keep ss)
