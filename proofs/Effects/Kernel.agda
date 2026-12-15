{-# OPTIONS --safe --without-K --two-level #-}

module Effects.Kernel where

open import Syntax hiding (Bool)
open import Model using (Env; ⊥; sound; evaluate; interpret; substitute)
open import Agda.Builtin.Equality using (_≡_) renaming (refl to rfl)
open import Foundation using (Bool; true; false; ℕ; ⊤; tt)
import Foundation as F
open import Effects.Tree as E using (∅; Signature; Reply)
import Effects.Rows as R
import Effects.Handler as H

-- For every open derivation and every realization of its assumptions,
-- semantic evaluation is structurally well founded. The empty row alone
-- supplies no such certificate for an arbitrary untyped machine.
total : (p : Program Γ S A) (ρ : Env Γ) → E.Finite (evaluate p ρ)
total p ρ = E.finite (evaluate p ρ)

closed-value : (p : Program ε ∅ A) → interpret A tt
closed-value p = E.run (evaluate p tt)

consistent : Program ε ∅ Empty → ⊥
consistent = closed-value

with-host : E.Host S → Program ε S Empty → ⊥
with-host host p = E.answer host (evaluate p tt)

-- Even the result of a request cannot be silently resized.
level-preserved : (p : Program Γ S (U i)) (ρ : Env Γ) → E.Tree S (Set i)
level-preserved = evaluate

substitution : (p : Program Γ S A) (σ : Sub Δ Γ) (ρ : Env Δ) →
               evaluate (rebase p σ) ρ ≡ evaluate p (substitute σ ρ)
substitution p σ ρ = rfl

stable-index : (p : Program Γ S A) (b : Program (Γ ▻ A) S B) (ρ : Env Γ) →
               evaluate (save-index p b) ρ ≡
               E.save {P = λ x → interpret B (ρ F., x)} (evaluate p ρ)
                      (λ x → evaluate b (ρ F., x))
stable-index p b ρ = rfl

-- The high-level parameter of a signature family is already fixed on
-- the outside of a request. Neither command nor reply transports it.
tag : Set i → Signature
tag _ = E.signature ⊤ (λ _ → ℕ)

high-index : Program ε (tag (Set₁)) (payload ℕ)
high-index = convert (known-response {S = tag Set₁} tt) (perform (tag Set₁) (literal tt))

inspect : Signature
inspect = E.signature Bool λ where
  true  → ℕ
  false → ⊤

supply : E.Host inspect
supply true = 37
supply false = tt

read : (x : Tm Γ (payload Bool)) → Program Γ inspect (response inspect x)
read x = perform inspect x

-- The return arm and the suffix after the resumption both live outside
-- the delimiter, with the correctly reindexed result in their context.
finish : Program Γ inspect A → Program Γ ∅ A
finish p = handle (widen R.first p) (return top)
                  (λ c → resume (literal (supply c)) (return top))

answer-type : (b : Bool) → Tm ε (payload (Reply inspect b))
answer-type b = cast (known-response {S = inspect} b)
                     (discharge (finish (read (literal b))))

answers : (b : Bool) → sound (answer-type b) tt ≡ supply b
answers b = rfl

indexed : Program ε inspect (Σ (payload Bool) (response inspect (cast (sub-payload wk) top)))
indexed = save-index (return (literal true)) (read (cast (sub-payload wk) top))

computed : closed-value (finish indexed) ≡ (true F., 37)
computed = rfl

-- The result of an aborting arm may live in a universe strictly above
-- the request signature. It never has to synthesize an empty reply.
high-abort : Program ε ∅ (U lzero)
high-abort = handle (widen R.first (perform H.never (literal tt)))
                    (return (cast (rev (sub-U wk)) (code Unit)))
                    (λ _ → abandon (return (code Nat)))

abort-result : closed-value high-abort ≡ ℕ
abort-result = rfl
