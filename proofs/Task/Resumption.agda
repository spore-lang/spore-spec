{-# OPTIONS --safe --without-K #-}

module Task.Resumption where

open import Foundation
open import Arithmetic.Natural using (_≤_; ≤-refl; ≤-step; ≤-trans; strict)
open import Task.Tree using (Signature; Command; Reply; Tree; done; ask)

-- A fixed input stream, queued early replies and mutable devices can all
-- be included in State. The handler describes one *logical* response.
-- It need not run at submission time and no liveness claim is made.
Handler : Signature → Set → Set
Handler S State = (q : Command S) → State → Reply S q × State

module Execution (S : Signature) (State A : Set) (handle : Handler S State) where

  data Event : Set where
    issued : Command S → Event
    received : (q : Command S) → Reply S q → Event

  record Outcome : Set where
    constructor outcome
    field
      trace : List Event
      value : A
      final : State
  open Outcome public

  prepend : Event → Outcome → Outcome
  prepend e (outcome es a s) = outcome (e ∷ es) a s

  blocking : Tree S A → State → Outcome
  blocking (done x) s = outcome [] x s
  blocking (ask q k) s with handle q s
  ... | r , s′ = prepend (issued q) (prepend (received q r) (blocking (k r) s′))

  -- These are host call coordinates, not task.Driver ticket numbers.
  record Key : Set where
    constructor key
    field
      instance-id : ℕ
      generation : ℕ

  next : Key → Key
  next (key i g) = key i (suc g)

  data Cursor : Set where
    active : Key → Tree S A → State → Cursor
    waiting : Key → (q : Command S) → (Reply S q → Tree S A) → State → Cursor

  -- A wake must belong to the outstanding invocation. There is no
  -- second submission rule at waiting, even with a queued early reply.
  data Action : Set where
    send : Action
    park : Action
    wake : Key → Action

  data Step : Cursor → Action → Cursor → Set where
    submit : ∀ {i q k s} → Step (active i (ask q k) s) send (waiting i q k s)
    pause : ∀ {i q k s} → Step (waiting i q k s) park (waiting i q k s)
    resume : ∀ {i q k s r s′} → handle q s ≡ (r , s′) →
             Step (waiting i q k s) (wake i) (active (next i) (k r) s′)

  no-resubmit : ∀ {i q k s u} → ¬ Step (waiting i q k s) send u
  no-resubmit ()

  routed : ∀ {i q k s j u} → Step (waiting i q k s) (wake j) u → i ≡ j
  routed (resume eq) = refl

  no-foreign-wake : ∀ {i q k s j u} → ¬ (Key.instance-id i ≡ Key.instance-id j) →
                    ¬ Step (waiting i q k s) (wake j) u
  no-foreign-wake neq action = neq (cong Key.instance-id (routed action))

  -- A reply stays consumed across an arbitrary finite prefix of the
  -- remaining invocation, even after further calls to the same operation.
  data Steps : Cursor → Cursor → Set where
    stay : ∀ {u} → Steps u u
    more : ∀ {u v w a} → Step u a v → Steps v w → Steps u w

  generation : Cursor → ℕ
  generation (active i _ _) = Key.generation i
  generation (waiting i _ _ _) = Key.generation i

  monotone : ∀ {u v} → Steps u v → generation u ≤ generation v
  monotone stay = ≤-refl _
  monotone (more submit rest) = monotone rest
  monotone (more pause rest) = monotone rest
  monotone (more (resume eq) rest) = ≤-trans (≤-step (≤-refl _)) (monotone rest)

  no-replay : ∀ {u v w z i} → Step u (wake i) v → Steps v w → ¬ Step w (wake i) z
  no-replay (resume eq) rest (resume eq′) = strict (monotone rest)

  -- Inspect the transition to record exactly what a host could observe.
  record-step : ∀ {u action v} → Step u action v → Outcome → Outcome
  record-step (submit {q = q}) = prepend (issued q)
  record-step pause = id
  record-step (resume {q = q} {r = r} eq) = prepend (received q r)

  data Finishes : Cursor → Outcome → Set where
    finish : ∀ {i x s} → Finishes (active i (done x) s) (outcome [] x s)
    advance : ∀ {u a v result} (e : Step u a v) →
              Finishes v result → Finishes u (record-step e result)

  -- The residual observation forgets only the number of pauses. The
  -- issue event has already happened at a waiting cursor.
  residual : Cursor → Outcome
  residual (active _ t s) = blocking t s
  residual (waiting _ q k s) with handle q s
  ... | r , s′ = prepend (received q r) (blocking (k r) s′)

  conserve : ∀ {u a v} (e : Step u a v) → residual u ≡ record-step e (residual v)
  conserve (submit {q = q} {s = s}) with handle q s
  ... | r , s′ = refl
  conserve pause = refl
  conserve (resume eq) rewrite eq = refl

  -- All finite executions have the same trace, result and final state
  -- as blocking execution, not just the same final value.
  sound : ∀ {u result} → Finishes u result → residual u ≡ result
  sound finish = refl
  sound (advance e rest) = trans (conserve e) (cong (record-step e) (sound rest))

  deterministic : ∀ {u x y} → Finishes u x → Finishes u y → x ≡ y
  deterministic first second = trans (sym (sound first)) (sound second)

  delay : ∀ {i q k s result} → ℕ → Finishes (waiting i q k s) result →
          Finishes (waiting i q k s) result
  delay zero rest = rest
  delay (suc n) rest = advance pause (delay n rest)

  -- Conversely, construct the stepped run for *any* finite delay at
  -- each call. Zero models a reply available before surrendering control.
  complete : (latency : Key → ℕ) (i : Key) (t : Tree S A) (s : State) →
             Finishes (active i t s) (blocking t s)
  complete latency i (done x) s = finish
  complete latency i (ask q k) s with handle q s in eq
  ... | r , s′ = advance submit
    (delay (latency i) (advance (resume eq) (complete latency (next i) (k r) s′)))
