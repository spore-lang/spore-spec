{-# OPTIONS --safe --without-K #-}

module Task.Race where

open import Foundation
open import Task.Tree using (Signature; signature; Command; Reply; Tree; done; ask)
open import Task.Structured as T using (Task; Cleanup; noop; cleanup-request)
open import Task.Cancellation using (CancelOutcome; cancelled; already-completed)
open import Task.Resumption using (Handler; module Execution)

-- A Race frontier after pure computation. A waiting branch has one
-- in-flight operation. Its reply determines the result and an arbitrary
-- dependent cleanup. This covers a single request or an acquire with an
-- immediate use. It does not flatten arbitrary nested task groups.
module Frontier (S : Signature) (A : Set) where
  record Pending : Set where
    constructor pending
    field
      command : Command S
      use : Reply S command → A
      release : Reply S command → Cleanup S
  open Pending public

  data Branch : Set where
    ready : A → Branch
    waiting : Pending → Branch

  -- Embedding in the same language of structured tasks as Task.bind.
  embed : Branch → Task S A
  embed (ready a) = T.done a
  embed (waiting p) = T.bracket A (command p) (T.done ∘ use p) (release p) T.done

  -- Each driver call is an ordinary typed suspension point. Either may
  -- answer only while both submissions are live. A buffered branch has
  -- no second opportunity to reply, and cleanup itself cannot be stopped.
  data Operation : Set where
    submit cleanup : Command S → Operation
    either : Command S → Command S → Operation
    wait : Command S → Operation
    cancel : Command S → Operation

  Answer : Operation → Set
  Answer (submit _) = ⊤
  Answer (cleanup _) = ⊤
  Answer (either q p) = Reply S q ⊎ Reply S p
  Answer (wait q) = Reply S q
  Answer (cancel q) = CancelOutcome S q

  Driver = signature Operation Answer
  Program = Tree Driver A

  clean : Cleanup S → Program → Program
  clean T.done tail = tail
  clean (T.step q k) tail =
    ask (cleanup q) λ _ → ask (wait q) λ r → clean (k r) tail

  after-stop : (p : Pending) → CancelOutcome S (command p) → Program → Program
  after-stop p cancelled tail = tail
  after-stop p (already-completed r) tail = clean (release p r) tail

  stop : Pending → Program → Program
  stop p tail = ask (cancel (command p)) λ ack → after-stop p ack tail

  -- If the loser answers first during cleanup, consume the buffered
  -- result only after all the winner's release steps. Skip the loser's
  -- use continuation. Its own release still precedes the outer tail.
  settle : Cleanup S → Pending → Program → Program
  settle T.done p tail = stop p tail
  settle (T.step q k) p tail =
    ask (cleanup q) λ _ → ask (either q (command p)) λ where
      (inl r) → settle (k r) p tail
      (inr b) → ask (wait q) λ r → clean (k r) (clean (release p b) tail)

  win : (p : Pending) → Reply S (command p) → Pending → Program
  win p r loser = settle (release p r) loser (done (use p r))

  start : Branch → Branch → Program
  start (ready x) _ = done x
  start (waiting p) (ready x) = ask (submit (command p)) λ _ → stop p (done x)
  start (waiting p) (waiting q) =
    ask (submit (command p)) λ _ → ask (submit (command q)) λ _ →
    ask (either (command p) (command q)) λ where
      (inl r) → win p r q
      (inr r) → win q r p

  module Proof (State : Set) (host : Handler Driver State) where
    module E = Execution Driver State A host

    data Always : Program → A → Set where
      now : ∀ {x} → Always (done x) x
      same-result : ∀ {x} (q : Operation) {k : Answer q → Program} →
                    ((r : Answer q) → Always (k r) x) → Always (ask q k) x

    realize : ∀ {t x} → Always t x → (s : State) → E.value (E.blocking t s) ≡ x
    realize now s = refl
    realize (same-result q hyp) s with host q s
    ... | r , s′ = realize (hyp r) s′

    clean-preserves : ∀ {t x} (c : Cleanup S) → Always t x → Always (clean c t) x
    clean-preserves T.done hyp = hyp
    clean-preserves (T.step q k) hyp = same-result (cleanup q) λ _ →
      same-result (wait q) λ r → clean-preserves (k r) hyp

    stop-preserves : ∀ {t x} (p : Pending) → Always t x → Always (stop p t) x
    stop-preserves p hyp = same-result (cancel (command p)) λ where
      cancelled → hyp
      (already-completed r) → clean-preserves (release p r) hyp

    preserves : ∀ {t x} (c : Cleanup S) (p : Pending) →
                Always t x → Always (settle c p t) x
    preserves T.done p hyp = stop-preserves p hyp
    preserves (T.step q k) p hyp = same-result (cleanup q) λ _ →
      same-result (either q (command p)) λ where
        (inl r) → preserves (k r) p hyp
        (inr b) → same-result (wait q) λ r →
          clean-preserves (k r) (clean-preserves (release p b) hyp)

    -- Universal in the host, all dependent release trees and all
    -- finite delays. A late sibling reply cannot overtake this winner.
    winner : (p : Pending) (r : Reply S (command p)) (loser : Pending) →
             ∀ {i s out} → E.Finishes (E.active i (win p r loser) s) out →
             E.value out ≡ use p r
    winner p r loser {s = s} run =
      trans (sym (cong E.value (E.sound run)))
            (realize (preserves (release p r) loser now) s)

    skip-right : ∀ (x : A) (b : Branch) (s : State) →
                 E.blocking (start (ready x) b) s ≡ E.outcome [] x s
    skip-right x b s = refl

    right-now : ∀ (p : Pending) (x : A) → Always (start (waiting p) (ready x)) x
    right-now p x = same-result (submit (command p)) λ _ → stop-preserves p now

-- Enumerate the order-sensitive cases without encoding a winner in the
-- expected host answer. The handler only chooses the next ready operation
-- or the outcome of an attempted cancellation.
module ToolTimer where
  data Request : Set where
    acquire timer close : Request
  protocol = signature Request (λ _ → ⊤)
  open Frontier protocol ℕ

  tool = pending acquire (λ _ → 1) (λ _ → cleanup-request protocol close)
  clock = pending timer (λ _ → 2) (λ _ → noop)
  job = start (waiting tool) (waiting clock)

  data Order : Set where
    timer-first acquisition-raced during-close after-close : Order

  choose : Order → (q : Operation) → Answer q
  choose _ (submit _) = tt
  choose _ (cleanup _) = tt
  choose _ (wait _) = tt
  choose timer-first (either acquire timer) = inr tt
  choose acquisition-raced (either acquire timer) = inr tt
  choose during-close (either close timer) = inr tt
  choose _ (either _ _) = inl tt
  choose acquisition-raced (cancel acquire) = already-completed tt
  choose _ (cancel _) = cancelled

  device : Order → Handler Driver (List Operation)
  device order q log = choose order q , log ++ (q ∷ [])

  module Run (order : Order) = Execution Driver (List Operation) ℕ (device order)

  starts = submit acquire ∷ submit timer ∷ either acquire timer ∷ []
  closing = cleanup close ∷ either close timer ∷ []

  -- Both the result and the exact host log hold for any number of
  -- interruptions at any of the driver calls (including cancel).
  record Expected (order : Order) (value : ℕ) (log : List Operation) : Set where
    field
      log-ok : Run.final {order} (Run.blocking order job []) ≡ log
      value-ok : Run.value {order} (Run.blocking order job []) ≡ value
    stepped : ∀ {i out} → Run.Finishes order (Run.active {order} i job []) out →
              (Run.value {order} out ≡ value) × (Run.final {order} out ≡ log)
    stepped finished rewrite sym (Run.sound order finished) = value-ok , log-ok

  stopped : Expected timer-first 2 (starts ++ (cancel acquire ∷ []))
  stopped = record { log-ok = refl ; value-ok = refl }

  -- After an AlreadyCompleted acknowledgement the acquisition is
  -- released exactly once. There is no second submit or use of the tool.
  acquired : Expected acquisition-raced 2
             (starts ++ (cancel acquire ∷ cleanup close ∷ wait close ∷ []))
  acquired = record { log-ok = refl ; value-ok = refl }

  -- The timer's arrival during close is consumed without a second cancel.
  buffered : Expected during-close 1 (starts ++ closing ++ (wait close ∷ []))
  buffered = record { log-ok = refl ; value-ok = refl }

  cancelled-timer : Expected after-close 1 (starts ++ closing ++ (cancel timer ∷ []))
  cancelled-timer = record { log-ok = refl ; value-ok = refl }

  -- Observe the same projection as the Spore race-order fixture. The
  -- fixture records submissions, acknowledgements and the final result.
  digit : Order → Operation → ℕ → ℕ
  digit _ (submit acquire) n = n * 10 + 1
  digit _ (submit timer) n = n * 10 + 2
  digit _ (cleanup close) n = n * 10 + 7
  digit order (cancel q) n with choose order (cancel q)
  ... | cancelled = n * 10 + 9
  ... | already-completed _ = n * 10 + 8
  digit _ _ n = n

  digits : Order → List Operation → ℕ → ℕ
  digits order [] n = n
  digits order (op ∷ ops) n = digits order ops (digit order op n)

  observed : Order → Program → ℕ
  observed order t =
    let out = Run.blocking order t []
    in digits order (Run.final {order} out) 0 * 10 + Run.value {order} out

  immediate-left = start (ready 1) (waiting clock)
  immediate-right = start (waiting clock) (ready 1)
