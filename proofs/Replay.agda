{-# OPTIONS --safe --without-K #-}

module Replay where

open import Foundation
open import Arithmetic.Integer using (ℤ; pos; neg)
import Arithmetic.Euclidean as D
import Arithmetic.Primitive as P
open import Task.Tree using (Signature; signature)
open import Task.Structured using (Task; done; suspend; with-resource; cleanup-request; _>>=ᵗ_)
open import Task.Cancellation as Cancel using (CancelOutcome; cancelled; already-completed; module Accounting; module Scenarios)
open import Task.Machine using (StateMachine; machine; simulate)

-- A replay obligation fixes both operands and the *observed* pair.
-- Agreement is with every implementation satisfying the Euclidean
-- specification, not just a comparison against a second quotient.
Division : ℤ → ℤ → ℤ × ℤ → Set
Division x d pair = D.Nonzero d × ((a : D.Euclidean x d) → D.observe a ≡ pair)

division : ∀ {x d pair} (valid : P.When (D.is-nonzero d)) →
           (P.compute P.quotient x d valid , P.compute P.remainder x d valid) ≡ pair →
           Division x d pair
division {x} {d} valid eq = nz , λ a → trans (D.agree a (D.divide-all x d nz)) eq
  where
  nz = D.certify (P.truth valid)

-- Structured Task resource cleanup replays: verify LIFO nesting and
-- 1-to-1 resource conservation on both normal completion and cancellation.
module BracketReplay (outer inner : ℕ) where
  open Accounting ℕ
  open Scenarios outer inner 0

  VerifiedNormal : List Event → Set
  VerifiedNormal observed =
    (nested-normal-log ≡ observed) ×
    (Exec [] (outer ∷ inner ∷ []) (inner ∷ outer ∷ []) observed [] ×
     (entries (outer ∷ inner ∷ []) ≅ entries (inner ∷ outer ∷ [])))

  verify-normal : {observed : List Event} → nested-normal-log ≡ observed →
                  VerifiedNormal observed
  verify-normal refl = refl , nested-normal , nested-normal-balanced

  VerifiedCancelled : List Event → Set
  VerifiedCancelled observed =
    (nested-cancelled-log ≡ observed) ×
    (Exec [] (outer ∷ inner ∷ []) (inner ∷ outer ∷ []) observed [] ×
     (entries (outer ∷ inner ∷ []) ≅ entries (inner ∷ outer ∷ [])))

  verify-cancelled : {observed : List Event} → nested-cancelled-log ≡ observed →
                     VerifiedCancelled observed
  verify-cancelled refl = refl , nested-cancelled , zero-leaks nested-cancelled

-- Acquire-vs-cancel race replay: verify that when `Driver.cancel` reports
-- `AlreadyCompleted`, the loser's cleanup runs to completion before `next`.
module RaceReplay (loser : ℕ) where
  open Accounting ℕ
  open Scenarios 0 0 loser

  VerifiedRace : List Event → Set
  VerifiedRace observed =
    (race-loser-cleanup-log ≡ observed) ×
    (Exec [] (loser ∷ []) (loser ∷ []) observed [] ×
     (entries (loser ∷ []) ≅ entries (loser ∷ [])))

  verify-race : {observed : List Event} → race-loser-cleanup-log ≡ observed →
                VerifiedRace observed
  verify-race refl = refl , race-loser-cleanup , race-loser-balanced

-- Bounded pure `task.Machine.simulate` replay over an event stream.
module MachineReplay where
  LogSig : Signature
  LogSig = signature ℕ (λ _ → ⊤)

  counter : StateMachine ℕ ℕ LogSig
  counter = machine zero (λ s e → (s + e) , (done tt ∷ []))

  VerifiedSimulate : List ℕ → ℕ → Set
  VerifiedSimulate evs final = simulate counter evs ≡ final

  verify-simulate : ∀ {evs final} → simulate counter evs ≡ final →
                    VerifiedSimulate evs final
  verify-simulate eq = eq
