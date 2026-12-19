{-# OPTIONS --safe --without-K #-}

module Platform.Process where

open import Foundation
open import Agda.Builtin.String using (String; primStringEquality)
open import Arithmetic.Natural using (bottom; rise; ≤-refl)
open import Task.Tree using (Signature; signature; Host)
open import Task.Structured using (Task; task-request; sequential; all-list; _>>=ᵗ_; done)
open import Task.Stream using (Step; end; yield; Stream; source)
import Task.Stream as Stream
import Platform.Services as Services
open import Platform.Capture
open import Platform.Encoding using (Byte)

record Command : Set where
  constructor command
  field
    tool : String
    arguments : List String
    input : Bytes

record Grant : Set where
  constructor grant
  field
    executable directory : String
    environment : List (String × String)

data Permission : Set where
  refuse : Permission
  allow : Grant → Permission

Policy : Set
Policy = ℕ → Command → Permission

data Status : Set where
  exited signaled : ℕ → Status

data Outcome : Set where
  denied unavailable start-failed : Outcome
  finished : Status → Bool → Pipe → Pipe → Outcome

data Sum : Set where
  forbidden busy : Sum
  value : ℕ → Sum

data Request : Set where
  run-tool : Command → Request
  compute : Bytes → Request

Reply : Request → Set
Reply (run-tool _) = Outcome
Reply (compute _) = Sum

jobs : Signature
jobs = signature Request Reply

capture : Command → Task jobs Outcome
capture cmd = task-request jobs (run-tool cmd)

squares : Bytes → Task jobs Sum
squares xs = task-request jobs (compute xs)

-- An authorized *attempt* may still fail. A raw request carries no
-- permission. The selected grant and the final arguments belong to
-- this instance, including when the same plan is reused elsewhere.
module Gate (policy : Policy) where
  record Attempt (owner : ℕ) (cmd : Command) : Set where
    constructor checked
    field
      target : Grant
      authorized : policy owner cmd ≡ allow target

  denied-no-attempt : ∀ {i cmd} → policy i cmd ≡ refuse → ¬ Attempt i cmd
  denied-no-attempt eq (checked g ok) with trans (sym eq) ok
  ... | ()

  module Instance (i : ℕ) (launch : (cmd : Command) → Attempt i cmd → Outcome)
                  (worker : Bytes → Sum) where
    apply-grant : (cmd : Command) (p : Permission) → policy i cmd ≡ p → Outcome × ℕ
    apply-grant cmd refuse _ = denied , 0
    apply-grant cmd (allow g) eq = launch cmd (checked g eq) , 1

    attempts : Command → ℕ
    attempts cmd = snd (apply-grant cmd (policy i cmd) refl)

    host : Host jobs
    host (run-tool cmd) = fst (apply-grant cmd (policy i cmd) refl)
    host (compute xs) = worker xs

    run : Command → Outcome
    run cmd = sequential host (capture cmd)

    same-request : (cmd : Command) → run cmd ≡ host (run-tool cmd)
    same-request cmd = refl

    rejected : (cmd : Command) → policy i cmd ≡ refuse → (run cmd , attempts cmd) ≡ (denied , 0)
    rejected cmd eq = denied-result (policy i cmd) refl eq
      where
      denied-result : (p : Permission) (ok : policy i cmd ≡ p) → p ≡ refuse →
                      apply-grant cmd p ok ≡ (denied , 0)
      denied-result refuse ok refl = refl

only : String → Policy
only name zero cmd = refuse
only name (suc i) (command tool args input) with primStringEquality name tool | args
... | true | [] = allow (grant "/bin/cat" "/" [])
... | _ | _ = refuse

-- The sequential mock returns status 7 and echoes two non-text bytes.
module PolicyReplay where
  module Access = Gate (only "filter")
  echo : ∀ {i} (cmd : Command) → Access.Attempt i cmd → Outcome
  echo cmd _ = finished (exited 7) true
    (observe 2 (Command.input cmd ∷ []) true) (observe 2 [] true)
  module A = Access.Instance 1 echo (λ _ → forbidden)
  module B = Access.Instance 0 echo (λ _ → forbidden)

  good bad other : Command
  good = command "filter" [] ((0 , bottom) ∷ (255 , ≤-refl 255) ∷ [])
  bad = command "filter" ("--write" ∷ []) []
  other = command "other" [] []

  score : Outcome → ℕ
  score (finished (exited n) _ (pipe (saved (a ∷ b ∷ []) _) _) _) = fst a + fst b + n
  score _ = 0

  Instances : ℕ → ℕ → ℕ → ℕ → Set
  Instances x y z count =
    (score (sequential A.host (capture good)) ≡ x) ×
    (score (sequential B.host (capture good)) ≡ y) × (score (A.run good) ≡ z) ×
    (A.attempts good + B.attempts good + A.attempts good ≡ count)

  Direct : ℕ → ℕ → ℕ → Set
  Direct x y count = (score (A.host (run-tool bad)) ≡ x) ×
                     (score (A.run other) ≡ y) × (A.attempts bad + A.attempts other ≡ count)

-- Replay the successful four-byte report. Arrival order is independent
-- of list position. The two squares requests carry data, not closures.
module Report where
  a b c d : Byte
  a = 1 , rise bottom
  b = 2 , rise (rise bottom)
  c = 3 , rise (rise (rise bottom))
  d = 4 , rise (rise (rise (rise bottom)))

  samples : Bytes
  samples = a ∷ b ∷ c ∷ d ∷ []

  export : Command
  export = command "exporter" [] samples

  module Access = Gate (only "exporter")

  echo : ∀ {i} (cmd : Command) → Access.Attempt i cmd → Outcome
  echo cmd _ = finished (exited 0) true
    (observe 4 (Command.input cmd ∷ []) true) (observe 4 [] true)

  sum : Bytes → ℕ
  sum [] = 0
  sum ((x , _) ∷ xs) = x * x + sum xs

  module Restricted = Access.Instance 0 echo (value ∘ sum)
  module Allowed = Access.Instance 1 echo (value ∘ sum)

  blocked : (Restricted.run export , Restricted.attempts export) ≡ (denied , 0)
  blocked = Restricted.rejected export refl

  allowed : Allowed.run export ≡
            finished (exited 0) true (pipe (saved samples false) true) (pipe (saved [] false) true)
  allowed = refl

  module Group = Services.Batch jobs Sum
  open Group using (entry; Collect; Consistent; add; none)

  work : Bytes → Group.Entry
  work xs = entry (compute xs) id (Allowed.host (compute xs))

  halves : List Group.Entry
  halves = work (a ∷ b ∷ []) ∷ work (c ∷ d ∷ []) ∷ []

  ordered : ∀ {vs} → Collect halves vs → vs ≡ value 5 ∷ value 25 ∷ []
  ordered schedule = Group.correct {h = Allowed.host} (add (add none)) schedule

  -- Only the successful shape of the report is projected to a natural.
  -- Error codes are checked separately by the host tests.
  combine : List Sum → ℕ
  combine (value x ∷ value y ∷ []) = x + y
  combine _ = 0

  score : Outcome → Task jobs ℕ
  score (finished (exited 0) true (pipe (saved (x ∷ y ∷ z ∷ w ∷ []) false) true) (pipe _ true)) =
    all-list (squares (x ∷ y ∷ []) ∷ squares (z ∷ w ∷ []) ∷ []) >>=ᵗ (done ∘ combine)
  score _ = done 0

  reports : Stream jobs (List Command) ℕ
  reports = source (export ∷ []) λ where
    [] → done end
    (cmd ∷ rest) → (capture cmd >>=ᵗ score) >>=ᵗ λ n → done (yield n rest)

  module Read = Stream.Prefix reports
  module Check = Read.Observe Allowed.host

  Verified : ℕ → Set
  Verified n = (sequential Allowed.host (Read.take 1) ≡ n ∷ []) ×
               (∀ {vs} → Collect halves vs → combine vs ≡ n)

  first : List ℕ → ℕ
  first [] = 0
  first (x ∷ _) = x

  verify : ∀ {n} → Check.values (Check.observe 1 (export ∷ [])) ≡ n ∷ [] → Verified n
  verify eq = trans (Check.ordered 1) eq ,
              λ schedule → trans (cong combine (ordered schedule)) (cong first eq)
