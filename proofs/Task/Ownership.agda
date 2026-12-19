{-# OPTIONS --safe --without-K #-}

module Task.Ownership where

open import Foundation
open import Arithmetic.Natural using (_<_; _≤_; ≤-refl; ≤-step; ≤-trans)
open import Task.Tree using (Signature; Command; Reply)
open import Task.Submission using (Key; Mode; Cancellable)
open import Task.Cancellation using (CancelOutcome; cancelled; already-completed)

-- A larger scope rank means a strictly longer lifetime in this model.
-- Acceptance is per submission and per pair of scopes. The first host
-- uses local-only, so no transfer (even to a larger rank) is available.
Acceptance : Set₁
Acceptance = Key → ℕ → ℕ → Set

local-only : Acceptance
local-only _ _ _ = ⊥

module Job (S : Signature) (q : Command S) (key : Key) (mode : Mode)
           (start : ℕ) (accept : Acceptance) where
  data Decision : Set where
    commit : Reply S q → Decision
    stop : Cancellable mode → Decision

  cancellation : Decision → CancelOutcome S q
  cancellation (commit r) = already-completed r
  cancellation (stop _) = cancelled

  data Phase : Set where
    running : Phase
    settling quiet clean published : Decision → Phase

  data Event : Set where
    transfer : ℕ → ℕ → Event
    choose : Decision → Event
    joined released : Event
    deliver : Decision → Event

  -- Newest event first. The history tracks the unique owner until
  -- delivery. A stop request and a host acknowledgement are separate.
  data History : ℕ → List Event → Phase → Set where
    begin : History start [] running
    adopt : ∀ {i j es} → History i es running → i < j → accept key i j →
            History j (transfer i j ∷ es) running
    decide : ∀ {i es} → History i es running → (d : Decision) →
             History i (choose d ∷ es) (settling d)
    join : ∀ {i es d} → History i es (settling d) → History i (joined ∷ es) (quiet d)
    release : ∀ {i es d} → History i es (quiet d) → History i (released ∷ es) (clean d)
    publish : ∀ {i es d} → History i es (clean d) → History i (deliver d ∷ es) (published d)

  -- A change of owner must end with an accepted transfer of this
  -- exact job. The prior owner remains responsible until then.
  responsible : ∀ {i es phase} → History i es phase →
                (i ≡ start) ⊎ (Σ ℕ λ j → (j < i) × accept key j i)
  responsible begin = inl refl
  responsible (adopt {i} _ lt approved) = inr (i , lt , approved)
  responsible (decide prev _) = responsible prev
  responsible (join prev) = responsible prev
  responsible (release prev) = responsible prev
  responsible (publish prev) = responsible prev

  monotone : ∀ {i es phase} → History i es phase → start ≤ i
  monotone begin = ≤-refl _
  monotone (adopt prev lt _) = ≤-trans (≤-step (monotone prev)) lt
  monotone (decide prev _) = monotone prev
  monotone (join prev) = monotone prev
  monotone (release prev) = monotone prev
  monotone (publish prev) = monotone prev

  -- A single decision is carried unchanged through quiescence and
  -- release. The prefix can contain transfers but no earlier delivery.
  data Transfers : List Event → Set where
    empty : Transfers []
    move : ∀ {i j es} → Transfers es → Transfers (transfer i j ∷ es)

  before : ∀ {i es} → History i es running → Transfers es
  before begin = empty
  before (adopt prev _ _) = move (before prev)

  barrier : ∀ {i es d} → History i es (published d) →
            Σ (List Event) λ xs → Transfers xs ×
              (es ≡ deliver d ∷ released ∷ joined ∷ choose d ∷ xs)
  barrier (publish (release (join (decide prev d)))) = _ , before prev , refl

  cancellable : ∀ {i es d} → History i es (published d) →
                cancellation d ≡ cancelled → Cancellable mode
  cancellable {d = commit _} history ()
  cancellable {d = stop allowed} history eq = allowed

module Local (S : Signature) (q : Command S) (key : Key) (mode : Mode) (start : ℕ) where
  open Job S q key mode start local-only

  same-scope : ∀ {i es phase} → History i es phase → i ≡ start
  same-scope history with responsible history
  ... | inl eq = eq
  ... | inr (_ , _ , ())
