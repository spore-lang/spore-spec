{-# OPTIONS --safe --without-K #-}

module Task.Stream where

open import Foundation
open import Arithmetic.Natural using (_≤_; bottom; rise)
open import Task.Tree using (Protocol; Host)
open import Task.Structured using (Task; done; _>>=ᵗ_; map-task; sequential; sequential-bind)

data Step {w} (State A : Set w) : Set w where
  end : Step State A
  yield : A → State → Step State A

record Stream {u v w} (S : Protocol u v) (State A : Set w) : Set (u ⊔ v ⊔ lsuc w) where
  constructor source
  field
    initial : State
    pull : State → Task S (Step State A)

open Stream public

-- This is a library fold on a natural number, including the absorbing
-- cursor after End. The source may continue forever, but the plan is finite.
module Prefix {u v w} {S : Protocol u v} {State A : Set w}
              (stream : Stream S State A) where
  data Cursor (B : Set w) : Set w where
    active : B → State → Cursor B
    finished : B → Cursor B

  total : ∀ {B} → Cursor B → B
  total (active acc _) = acc
  total (finished acc) = acc

  update : ∀ {B} → (B → A → B) → B → Step State A → Cursor B
  update f acc end = finished acc
  update f acc (yield x s) = active (f acc x) s

  advance : ∀ {B} → (B → A → B) → Cursor B → Task S (Cursor B)
  advance f (finished acc) = done (finished acc)
  advance f (active acc s) = map-task (update f acc) (pull stream s)

  plan : ∀ {B} → (B → A → B) → ℕ → Cursor B → Task S (Cursor B)
  plan f zero c = done c
  plan f (suc n) c = plan f n c >>=ᵗ advance f

  fold : ∀ {B} → (B → A → B) → ℕ → B → Task S B
  fold f n b = map-task total (plan f n (active b (initial stream)))

  reverse : List A → List A → List A
  reverse [] ys = ys
  reverse (x ∷ xs) ys = reverse xs (x ∷ ys)

  push : List A → A → List A
  push xs x = x ∷ xs

  take : ℕ → Task S (List A)
  take n = map-task (λ xs → reverse xs []) (fold push n [])

  zero-pulls : take 0 ≡ done []
  zero-pulls = refl

  stopped : ∀ {B} (f : B → A → B) (acc : B) (n : ℕ) →
            plan f n (finished acc) ≡ done (finished acc)
  stopped f acc zero = refl
  stopped f acc (suc n) rewrite stopped f acc n = refl

  -- A trace records top-level pulls, not the number of requests inside
  -- one pull. It is a reference observation under a fixed total handler.
  module Observe (h : Host S) where
    record Trace : Set w where
      constructor trace
      field
        states : List State
        values : List A
    open Trace public

    read : State → Step State A
    read s = sequential h (pull stream s)

    observe : ℕ → State → Trace
    observe zero s = trace [] []
    observe (suc n) s with read s
    ... | end = trace (s ∷ []) []
    ... | yield x t = trace (s ∷ states (observe n t)) (x ∷ values (observe n t))

    -- Either all fuel went to yields or exactly one pull saw End.
    counted : (n : ℕ) (s : State) →
      let t = observe n s
          p = length (states t)
          a = length (values t)
      in (p ≤ n) × (((p ≡ n) × (a ≡ n)) ⊎ (p ≡ suc a))
    counted zero s = bottom , inl (refl , refl)
    counted (suc n) s with read s
    ... | end = rise bottom , inr refl
    ... | yield x t with counted n t
    ...   | bound , inl (p , a) = rise bound , inl (cong suc p , cong suc a)
    ...   | bound , inr p = rise bound , inr (cong suc p)

    module Simulation {B : Set w} (f : B → A → B) where
      next : Cursor B → Cursor B
      next c = sequential h (advance f c)

      -- Reassociate the library's left fold to expose its first pull.
      first : (n : ℕ) (c : Cursor B) →
              sequential h (plan f (suc n) c) ≡ sequential h (plan f n (next c))
      first zero c = refl
      first (suc n) c =
        trans (sequential-bind h (plan f (suc n) c) (advance f))
          (trans (cong next (first n c)) (sym (sequential-bind h (plan f n (next c)) (advance f))))

      collect : B → List A → B
      collect acc [] = acc
      collect acc (x ∷ xs) = collect (f acc x) xs

      result : (n : ℕ) (acc : B) (s : State) →
               total (sequential h (plan f n (active acc s))) ≡ collect acc (values (observe n s))
      result zero acc s = refl
      result (suc n) acc s
        rewrite first n (active acc s)
              | sequential-bind h (pull stream s) (λ x → done (update f acc x))
        with read s
      ... | end rewrite stopped f acc n = refl
      ... | yield x t = result n (f acc x) t

      correct : (n : ℕ) (acc : B) →
                sequential h (fold f n acc) ≡ collect acc (values (observe n (initial stream)))
      correct n acc = trans
        (sequential-bind h (plan f n (active acc (initial stream))) (λ c → done (total c)))
        (result n acc (initial stream))

    module Collect = Simulation push

    restore : (xs acc : List A) →
              reverse (Collect.collect acc xs) [] ≡ reverse acc xs
    restore [] acc = refl
    restore (x ∷ xs) acc = restore xs (x ∷ acc)

    ordered : (n : ℕ) → sequential h (take n) ≡ values (observe n (initial stream))
    ordered n =
      trans (sequential-bind h (fold push n []) (λ xs → done (reverse xs [])))
        (trans (cong (λ xs → reverse xs []) (Collect.correct n []))
               (restore (values (observe n (initial stream))) []))
