{-# OPTIONS --safe --without-K #-}

module Task.Desugar where

open import Foundation
open import Task.Tree using (Signature; ∅; Host)
open import Task.Structured using
  (Task; done; _>>=ᵗ_; sequential; sequential-bind; run-empty; _≈ᵗ_; sameᵗ; right-idᵗ; assocᵗ)

-- Core ANF AST for a `task { ... }` block expression (`S-task`):
-- every `await` is bound left-to-right into a pure continuation without
-- introducing runtime stack capture, coroutines, or continuation types.
data Block (S : Signature) : Set → Set₁ where
  ret       : {A : Set} → A → Block S A
  tail-wait : {A : Set} → Task S A → Block S A
  let-pure  : {A B : Set} → A → (A → Block S B) → Block S B
  let-await : {A B : Set} → Task S A → (A → Block S B) → Block S B

desugar : {S : Signature} {A : Set} → Block S A → Task S A
desugar (ret a) = done a
desugar (tail-wait t) = t
desugar (let-pure a k) = desugar (k a)
desugar (let-await t k) = t >>=ᵗ (λ a → desugar (k a))

-- Tail `await` reduces without an extra `bind(..., x => done(x))` wrapper,
-- yet remains structurally equivalent to binding into `ret`.
tail-equivalent : {S : Signature} {A : Set} (t : Task S A) →
                  desugar (let-await t ret) ≈ᵗ desugar (tail-wait t)
tail-equivalent = right-idᵗ

-- Left-to-right evaluation order under pure deterministic simulation.
simulate-let-await : {S : Signature} {A B : Set} (h : Host S)
                     (t : Task S A) (k : A → Block S B) →
                     sequential h (desugar (let-await t k)) ≡
                     sequential h (desugar (k (sequential h t)))
simulate-let-await h t k = sequential-bind h t (λ a → desugar (k a))

-- Nested `task { ... }` blocks compose associatively via `Task.bind`.
nested-assoc : {S : Signature} {A B C : Set}
               (t : Task S A) (f : A → Task S B) (k : B → Block S C) →
               desugar (let-await (t >>=ᵗ f) k) ≈ᵗ
               desugar (let-await t (λ a → let-await (f a) k))
nested-assoc t f k = assocᵗ t f (λ b → desugar (k b))

-- Pure consistency: `task { ... }` surface sugar adds no power to inhabit
-- `Empty` over the empty request signature `∅`.
consistent : Block ∅ ⊥ → ⊥
consistent b = run-empty (desugar b)
