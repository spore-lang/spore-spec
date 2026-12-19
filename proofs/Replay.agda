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

  counter : StateMachine ℕ ℕ (Task LogSig ⊤)
  counter = machine zero (λ s e → (s + e) , (done tt ∷ []))

  VerifiedSimulate : List ℕ → ℕ → Set
  VerifiedSimulate evs final = simulate counter evs ≡ final

  verify-simulate : ∀ {evs final} → simulate counter evs ≡ final →
                    VerifiedSimulate evs final
  verify-simulate eq = eq

module Log = Accounting ℕ
module Nested = BracketReplay 1 2
module Racing = RaceReplay 1

-- No acquisition committed. The winner may proceed without a release.
module Uncommitted where
  open Log
  Verified : List Event → Set
  Verified observed = ((continued ∷ []) ≡ observed) × Exec [] [] [] observed []

  verify : ∀ {observed} → (continued ∷ []) ≡ observed → Verified observed
  verify refl = refl , cancel-clean (proceed-next halt)

-- Completed requests and the value that reaches the caller are separate
-- observations. This fragment covers successful sequential executions with
-- an echo driver. It makes no assumption that a reply is safe to retain.
module ScopeReplay where
  open import Task.Structured using (Cleanup; bracket; run-cleanup; task-request; request-then; sequential)

  protocol : Signature
  protocol = signature ℕ (λ _ → ℕ)

  data Runs {w : Level} : {A : Set w} → Task protocol A → List ℕ → A → Set (lsuc w) where
    finish : ∀ {A} {x : A} → Runs (done x) [] x
    wait : ∀ {A q log x} {k : ℕ → Task protocol A} →
           Runs (k q) log x → Runs (suspend q k) (q ∷ log) x
    scope : ∀ {A B q first last x y}
            {use : ℕ → Task protocol B} {release : ℕ → Cleanup protocol}
            {next : B → Task protocol A} →
            Runs (use q) first x → Runs (next x) last y →
            Runs (bracket B q use release next)
                 (q ∷ first ++ run-cleanup id (release q) ++ last) y

  -- Recording cleanup does not change the answer of the existing
  -- sequential interpreter, even when the answer is a function or task.
  agrees : ∀ {w} {A : Set w} {work : Task protocol A} {log x} →
           Runs work log x → sequential id work ≡ x
  agrees finish = refl
  agrees (wait rest) = agrees rest
  agrees (scope body next) rewrite agrees body = agrees next

  scoped : ∀ {w} {A : Set w} → (ℕ → Task protocol A) → Task protocol A
  scoped use = with-resource 1 use (λ h → cleanup-request protocol (h + 4))

  content handle now : Task protocol ℕ
  content = scoped λ h → task-request protocol (h + 1)
  handle = scoped done
  now = task-request protocol 1 >>=ᵗ λ n → task-request protocol (n + 1)

  captured : Task protocol (⊤ → ℕ)
  captured = scoped λ h → done (λ _ → h)

  -- Returning a task is itself a higher-level result. Only the caller
  -- executes the saved request, outside the recorded outer task.
  later : Task protocol (Task protocol ℕ)
  later = done (task-request protocol 2)

  execute : Task protocol ℕ → ℕ
  execute = sequential id

  later-trace : Runs later [] (task-request protocol 2)
  later-trace = finish

  -- An arbitrary higher plan returned by a single dependent suspension.
  -- The scope closes before any request inside the saved plan executes.
  prepare : (ℕ → Task protocol ℕ) → Task protocol (Task protocol ℕ)
  prepare select = scoped λ h → request-then protocol (h + 1) λ n → done (select n)

  prepared : (select : ℕ → Task protocol ℕ) →
             Runs (prepare select) (1 ∷ 2 ∷ 5 ∷ []) (select 2)
  prepared select = scope (wait finish) finish

  plan = prepare (λ n → task-request protocol (n + 1))
  plan-trace : Runs plan (1 ∷ 2 ∷ 5 ∷ []) (task-request protocol 3)
  plan-trace = prepared (λ n → task-request protocol (n + 1))

  content-trace : Runs content (1 ∷ 2 ∷ 5 ∷ []) 2
  content-trace = scope (wait finish) finish

  handle-trace : Runs handle (1 ∷ 5 ∷ []) 1
  handle-trace = scope finish finish

  captured-trace : Runs captured (1 ∷ 5 ∷ []) (λ _ → 1)
  captured-trace = scope finish finish

  now-trace : Runs now (1 ∷ 2 ∷ []) 2
  now-trace = wait (wait finish)

  -- The sample encodes each of the commands 1, 2 and 5 as one digit.
  digits : ℕ → List ℕ → ℕ
  digits n [] = n
  digits n (q ∷ qs) = digits (n * 10 + q) qs

  -- Both executions and the intermediate log are observed separately.
  Stages : ℕ → ℕ → ℕ → Set₂
  Stages before after result = Σ (List ℕ) λ first → Σ (List ℕ) λ last →
    Σ (Task protocol ℕ) λ saved →
    Runs plan first saved × Runs saved last result ×
    (digits 0 first ≡ before) × (digits 0 (first ++ last) ≡ after)

  verify-stages : ∀ {before after result} → 125 ≡ before → 1253 ≡ after → 3 ≡ result →
                  Stages before after result
  verify-stages refl refl refl =
    _ , _ , _ , plan-trace , wait finish , refl , refl

  Observed : ∀ {w} {A : Set w} → Task protocol A → (A → ℕ) → ℤ × ℤ → Set (lsuc w)
  Observed work expose pair = Σ (List ℕ) λ log → Σ _ λ x →
    Runs work log x × (sequential id work ≡ x) ×
    ((pos (digits 0 log) , pos (expose x)) ≡ pair)

  verify : ∀ {w} {A : Set w} {work : Task protocol A} {expose : A → ℕ} {log x pair} →
           Runs work log x → (pos (digits 0 log) , pos (expose x)) ≡ pair →
           Observed work expose pair
  verify {log = log} {x} run eq = log , x , run , agrees run , eq

module TupleReplay where
  open import Evidence.Decision using (hit)
  open import Evidence.Tuple
  open import Task.Structured using (task-request; sequential)

  protocol : Signature
  protocol = signature ℕ (λ _ → ℕ)

  pair : Shape
  pair = slot ℕ (λ _ → slot ℕ (λ _ → unit))

  sources : Inputs protocol pair
  sources = cell (task-request protocol 1) λ _ →
            cell (task-request protocol 2) λ _ → empty

  -- (0, _) => 7, (1, let n) => n, _ => 8
  zero-first retry-arm fallback guard-arm : Row ℕ pair
  zero-first = inspect λ where
    zero → inspect λ _ → accept 7
    (suc _) → reject
  retry-arm = inspect λ where
    1 → inspect accept
    _ → reject
  fallback = accept 8
  guard-arm = inspect λ where
    zero → inspect λ where
      2 → accept 7
      _ → reject
    (suc _) → reject

  from-pair : Values pair → ℕ
  from-pair (zero , _) = 7
  from-pair (suc _ , _) = 8

  short retry strict-pair guard : List (Row ℕ pair)
  short = zero-first ∷ fallback ∷ []
  retry = zero-first ∷ retry-arm ∷ fallback ∷ []
  strict-pair = capture pair from-pair ∷ []
  guard = guard-arm ∷ fallback ∷ []

  -- The same result for every saved pair, despite different demands.
  same-value : (v : Values pair) → ordered short v ≡ hit (from-pair v)
  same-value (zero , _) = refl
  same-value (suc _ , _) = refl

  -- The measured journal consists of the submitted slot numbers followed
  -- by the returned value. Both observations are checked.
  Verified : List (Row ℕ pair) → List ℕ → Set
  Verified rows observed =
    let outcome = sequential id (run 1 (merge rows) sources)
    in Σ ℕ λ n →
       (fst outcome ++ (n ∷ []) ≡ observed) ×
       (snd outcome ≡ hit n) ×
       Prefix 1 (fst outcome) ×
       (snd outcome ≡ ordered rows (values id sources))

  verify : (rows : List (Row ℕ pair)) {observed : List ℕ} {n : ℕ} →
           let outcome = sequential id (run 1 (merge rows) sources)
           in (snd outcome ≡ hit n) →
              (fst outcome ++ (n ∷ []) ≡ observed) → Verified rows observed
  verify rows {n = n} result trace = n , trace , result , shared id 1 rows sources

-- Mirror the dependent stream fixture. One pull issues one read in
-- this particular source. The general stream theorem counts pulls.
module StreamReplay where
  import Task.Stream as Stream
  import Task.Structured as T
  import Task.Race as Race
  import Task.Resumption as Resume

  data Request : Set where
    acquire close : Request
    read : ℕ → Request

  Reply : Request → Set
  Reply acquire = ℕ
  Reply close = ⊤
  Reply (read _) = Stream.Step ℕ ℕ

  protocol = signature Request Reply

  respond : (q : Request) → Reply q
  respond acquire = 2
  respond close = tt
  respond (read 4) = Stream.end
  respond (read n) = Stream.yield n (suc n)

  source : Stream.Stream protocol ℕ ℕ
  source = Stream.source (respond acquire) λ s → T.task-request protocol (read s)

  module Plan = Stream.Prefix source
  module Check = Plan.Observe respond

  digit : Request → ℕ
  digit acquire = 1
  digit (read n) = n
  digit close = 9

  encode : ℕ → List ℕ → ℕ
  encode n [] = n
  encode n (x ∷ xs) = encode (n * 10 + x) xs

  pack : List ℕ → ℕ
  pack [] = 0
  pack (x ∷ xs) = x + 10 * pack xs

  bracket : List ℕ → List ℕ
  bracket steps = digit acquire ∷ steps ++ map digit (T.run-cleanup respond (cleanup-request protocol close))

  actions : ℕ → List ℕ
  actions n = bracket (Check.states (Check.observe n (respond acquire)))

  Verified : ℕ → ℕ → ℕ → Set
  Verified n result log = (pack (T.sequential respond (Plan.take n)) ≡ result) ×
                          (encode 0 (actions n) ≡ log)

  verify : ∀ n {result log} → pack (Check.values (Check.observe n 2)) ≡ result →
           encode 0 (actions n) ≡ log → Verified n result log
  verify n eq log = trans (cong pack (Check.ordered n)) eq , log

  repeated : ℕ
  repeated = encode 0 (actions 1 ++ actions 1)

  module F = Race.Frontier protocol ℕ
  open F using (submit; cleanup; wait; cancel; either)

  -- Only the first suspension is reached before the right branch wins.
  first-pull : Σ (Reply (read 2) → Task protocol (List ℕ))
                 (λ k → Plan.take 2 ≡ suspend (read 2) k)
  first-pull = _ , refl

  drive : Resume.Handler F.Driver (List ℕ)
  drive (submit q) log = tt , log ++ (digit q ∷ [])
  drive (cleanup q) log = tt , log ++ (digit q ∷ [])
  drive (wait q) log = respond q , log
  drive (either q p) log = inl (respond q) , log
  drive (cancel q) log = cancelled , log ++ (8 ∷ [])

  module Run = Resume.Execution F.Driver (List ℕ) ℕ drive
  pending = F.pending (read 2) (λ _ → 1) (λ _ → T.noop)
  race = Run.blocking (F.start (F.waiting pending) (F.ready 0)) []

  Cancelled : ℕ → ℕ → Set
  Cancelled result log = (Run.value race ≡ result) ×
                         (encode 0 (bracket (Run.final race)) ≡ log)
