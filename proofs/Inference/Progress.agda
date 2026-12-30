{-# OPTIONS --safe --without-K #-}

-- Recursive edges of the structural conversion check. Heights measure
-- the *input* core terms, before head reduction. A generated obligation
-- (eta, renaming or branch alignment) has no size premise.
module Inference.Progress where

open import Foundation
import Inference.Structural as S
open import Arithmetic.Natural using (_<_; _≤_; bottom; rise; unrise; strict; ≤-refl; ≤-step; ≤-trans)
open import Data.WellFounded using (WF; Lex; first; later; lex; natural; no-chain; module Measure)

private
  variable
    m n a b c d : ℕ

  fits : ∀ u v → Dec (u ≤ v)
  fits zero _ = yes bottom
  fits (suc _) zero = no λ ()
  fits (suc u) (suc v) with fits u v
  ... | yes p = yes (rise p)
  ... | no p = no (p ∘ unrise)

data Descent (parent child : ℕ) : Set where
  direct : child < parent → Descent parent child
  exposed : ∀ head → child < head → Descent parent child
  generated : Descent parent child

-- Keep the last unit for as long as head reduction exposes a
-- constructor no taller than the input. No step replenishes a zero.
policy : ℕ → ℕ → S.Rule
policy raw head with fits head raw
... | yes _ = S.non-growing
... | no _ = S.expanded

measured : ∀ {k} → k ≤ a → policy a k ≡ S.non-growing
measured {a} {k} p with fits k a
... | yes _ = refl
... | no bad = abort (bad p)

next : ℕ → Descent a c → ℕ
next zero _ = zero
next (suc n) (direct _) = S.remaining S.original (suc n)
next (suc n) generated = S.remaining S.expanded (suc n)
next {a} (suc n) (exposed k _) = S.remaining (policy a k) (suc n)

-- Every descent consumes at most one unit. Hence an independently
-- computed bound on the remaining depth suffices for all policies.
reserve : ∀ n (p : Descent a c) → n ≤ next (suc n) p
reserve n (direct _) = ≤-step (≤-refl _)
reserve n generated = ≤-refl _
reserve {a} n (exposed k _) with policy a k
... | S.original = ≤-step (≤-refl _)
... | S.expanded = ≤-refl _
... | S.non-growing = last-unit n
  where
  last-unit : ∀ n → n ≤ S.remaining S.non-growing (suc n)
  last-unit zero = bottom
  last-unit (suc _) = ≤-refl _

keeps : ∀ {k} (p : c < k) → k ≤ a → next {a} 1 (exposed k p) ≡ 1
keeps p h = cong (λ r → S.remaining r 1) (measured h)

-- A zero counter is inert even when its side grows arbitrarily.
-- Erasing its height is essential when the other side makes progress.
private
  rank : ℕ → ℕ → ℕ × ℕ
  rank zero _ = 0 , 0
  rank (suc n) h = suc n , h

  Order = Lex _<_ _<_

  shrinks : ∀ n (p : Descent a c) → Order (rank (next (suc n) p) c) (rank (suc n) a)
  shrinks n (direct p) = later p
  shrinks zero generated = first (≤-refl 1)
  shrinks (suc n) generated = first (≤-refl _)
  shrinks {a} (suc n) (exposed k p) with fits k a
  ... | yes _ = first (≤-refl _)
  ... | no _ = first (≤-refl _)
  shrinks {a} zero (exposed k p) with fits k a
  ... | yes q = later (≤-trans p q)
  ... | no _ = first (≤-refl 1)

State = (ℕ × ℕ) × (ℕ × ℕ)

data Active : ℕ → ℕ → Set where
  left : Active (suc m) n
  right : Active 0 (suc n)

data Step : State → State → Set where
  descend : Active m n → (x : Descent a c) (y : Descent b d) →
    Step ((next m x , c) , (next n y , d)) ((m , a) , (n , b))

private
  measure : State → State
  measure ((m , a) , (n , b)) = rank m a , rank n b

  decreases : ∀ {s t} → Step s t → Lex Order Order (measure s) (measure t)
  decreases (descend left x y) = first (shrinks _ x)
  decreases (descend right x y) = later (shrinks _ y)

terminates : WF Step
terminates = Measure.sound {R = Step} measure decreases (lex (lex natural natural) (lex natural natural))

no-loop : ∀ s → ¬ Step s s
no-loop s p = no-chain (λ _ → s) (terminates s) (λ _ → p)

private
  -- Recursive calls on exactly the old inputs under taller records.
  taller : ∀ k → next {k} 1 (exposed (suc k) (≤-refl _)) ≡ 0
  taller k with fits (suc k) k
  ... | yes p = abort (strict p)
  ... | no _ = refl

  both-grow : ∀ a b → Step ((0 , a) , (0 , b)) ((1 , a) , (1 , b))
  both-grow a b = subst (λ t → Step t ((1 , a) , (1 , b)))
    (cong₂ (λ m n → (m , a) , (n , b)) (taller a) (taller b))
    (descend left (exposed (suc a) (≤-refl _)) (exposed (suc b) (≤-refl _)))
