{-# OPTIONS --safe --without-K #-}

module Levels.Formation where

open import Foundation
open import Levels.Order
open import Levels.Decision
open import Arithmetic.Natural using (+-assoc)

data Expression : Set where
  number variable-at : ℕ → Expression
  add : Expression → ℕ → Expression
  max : Expression → Expression → Expression

interpret : Expression → Env → ℕ
interpret (number k) ρ = k
interpret (variable-at x) ρ = ρ x
interpret (add u n) ρ = interpret u ρ + n
interpret (max u v) ρ = interpret u ρ ∨ interpret v ρ

shift : Normal → ℕ → Normal
shift (atom (numeral k)) n = atom (numeral (k + n))
shift (atom (shifted x k)) n = atom (shifted x (k + n))
shift (join u v) n = join (shift u n) (shift v n)

distribute : (a b n : ℕ) → (a ∨ b) + n ≡ (a + n) ∨ (b + n)
distribute a b n rewrite +-comm (a ∨ b) n | +-comm a n | +-comm b n = left-add n a b
  where
  left-add : (n a b : ℕ) → n + (a ∨ b) ≡ (n + a) ∨ (n + b)
  left-add zero a b = refl
  left-add (suc n) a b = cong suc (left-add n a b)

moved : (u : Normal) (n : ℕ) (ρ : Env) → value (shift u n) ρ ≡ value u ρ + n
moved (atom (numeral k)) n ρ = refl
moved (atom (shifted x k)) n ρ = sym (+-assoc (ρ x) k n)
moved (join u v) n ρ = trans (cong₂ _∨_ (moved u n ρ) (moved v n ρ))
                              (sym (distribute (value u ρ) (value v ρ) n))

normalize : Expression → Normal
normalize (number k) = atom (numeral k)
normalize (variable-at x) = atom (shifted x 0)
normalize (add u n) = shift (normalize u) n
normalize (max u v) = join (normalize u) (normalize v)

sound : (u : Expression) (ρ : Env) → value (normalize u) ρ ≡ interpret u ρ
sound (number k) ρ = refl
sound (variable-at x) ρ = +-zero (ρ x)
sound (add u n) ρ = trans (moved (normalize u) n ρ) (cong (_+ n) (sound u ρ))
sound (max u v) ρ = cong₂ _∨_ (sound u ρ) (sound v ρ)

infix 4 _≃_
_≃_ : Expression → Expression → Set
u ≃ v = (ρ : Env) → interpret u ρ ≡ interpret v ρ

-- Formation constraints are exact. A one-sided inequality is never
-- accepted in place of this test.
check : (u v : Expression) → Dec (u ≃ v)
check u v with equal? (normalize u) (normalize v)
... | yes p = yes λ ρ → trans (sym (sound u ρ)) (trans (p ρ) (sound v ρ))
... | no ne = no λ p → ne (λ ρ → trans (sound u ρ) (trans (p ρ) (sym (sound v ρ))))

module Substitute (σ : ℕ → Expression) where
  apply : Expression → Expression
  apply (number k) = number k
  apply (variable-at x) = σ x
  apply (add u n) = add (apply u) n
  apply (max u v) = max (apply u) (apply v)

  realize : Env → Env
  realize ρ x = interpret (σ x) ρ

  substitution : (u : Expression) (ρ : Env) → interpret (apply u) ρ ≡ interpret u (realize ρ)
  substitution (number k) ρ = refl
  substitution (variable-at x) ρ = refl
  substitution (add u n) ρ = cong (_+ n) (substitution u ρ)
  substitution (max u v) ρ = cong₂ _∨_ (substitution u ρ) (substitution v ρ)

  preserves : ∀ {u v} → u ≃ v → apply u ≃ apply v
  preserves {u} {v} p ρ =
    trans (substitution u ρ) (trans (p (realize ρ)) (sym (substitution v ρ)))

successor : (u : Expression) (ρ : Env) → interpret (add u 1) ρ ≡ suc (interpret u ρ)
successor u ρ = trans (+-suc (interpret u ρ) 0) (cong suc (+-zero _))

no-collapse : (u : Expression) → ¬ (u ≃ add u 1)
no-collapse u p = strict (subst (λ n → n ≤ interpret u flat)
  (trans (p flat) (successor u flat)) (≤-refl _))

higher-absorbs : (u : Expression) → max u (add u 1) ≃ add u 1
higher-absorbs u ρ = dominate (below-sum (interpret u ρ) 1)
