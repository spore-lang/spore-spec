{-# OPTIONS --safe --without-K #-}

module Task.Cancellation where

open import Foundation
open import Arithmetic.Natural using (+-assoc; +-swap)
open import Task.Tree as T using (Signature; signature; Command; Reply; Tree; done; ask; Host)
open import Task.Structured using (Cleanup; _thenᶜ_; run-cleanup; run-cleanup-then)

-- ---------------------------------------------------------------------------
-- 1. Impossibility on plain request trees (why Bracket + Cleanup are needed)
-- ---------------------------------------------------------------------------
-- Erasing the distinction between an ordinary cancellable request and an
-- uninterruptible cleanup step collapses both into the exact same plain
-- `Tree`. No predicate on plain `Tree` alone can simultaneously permit
-- cancelling the ordinary request and forbid cancelling the cleanup.
module Interface where
  flush : Signature
  flush = signature ⊤ (λ _ → ⊤)

  data Kind : Set where
    ordinary  : Kind
    mandatory : Kind

  forget : Kind → Tree flush ℕ
  forget ordinary  = ask tt (λ _ → done 1)
  forget mandatory = ask tt (λ _ → done 1)

  Cancellable : Kind → Set
  Cancellable ordinary  = ⊤
  Cancellable mandatory = ⊥

  insufficient : (allow-cancel : Tree flush ℕ → Set) →
                 (∀ k → Cancellable k → allow-cancel (forget k)) →
                 (∀ k → allow-cancel (forget k) → Cancellable k) → ⊥
  insufficient allow-cancel complete safe =
    safe mandatory (complete ordinary tt)

-- ---------------------------------------------------------------------------
-- 2. Driver cancellation outcome & structured cleanup conservation
-- ---------------------------------------------------------------------------
-- Exact match to `task.CancelOutcome` in spec/stdlib/task.sp: when a parent
-- cancels an in-flight `acquire`, the host either prevented resource creation
-- (`cancelled`) or had already completed acquisition (`already-completed r`).
data CancelOutcome (S : Signature) (q : Command S) : Set where
  cancelled         : CancelOutcome S q
  already-completed : Reply S q → CancelOutcome S q

module Accounting {i : Level} (Job : Set i) where

  data Event : Set i where
    acquired : Job → Event
    released : Job → Event
    continued : Event

  -- Position-preserving multiset inventory for exact 1-to-1 accounting of
  -- acquired resources and executed uninterruptible cleanups.
  record Inventory : Set (lsuc lzero ⊔ i) where
    constructor inv
    field
      Position : Set
      payload  : Position → Job
  open Inventory public

  empty-inv : Inventory
  empty-inv = inv ⊥ (λ ())

  single : Job → Inventory
  single x = inv ⊤ (λ _ → x)

  infixr 5 _∪_
  _∪_ : Inventory → Inventory → Inventory
  a ∪ b = inv (Position a ⊎ Position b) λ where
    (inl x) → payload a x
    (inr y) → payload b y

  infix 3 _≅_
  record _≅_ (a b : Inventory) : Set i where
    constructor match
    field
      send    : Position a → Position b
      source  : Position b → Position a
      recover : ∀ x → source (send x) ≡ x
      cover   : ∀ y → send (source y) ≡ y
      retain  : ∀ x → payload b (send x) ≡ payload a x
  open _≅_ public

  private variable
    a b c d : Inventory

  unchanged : a ≅ a
  unchanged = match id id (λ _ → refl) (λ _ → refl) (λ _ → refl)

  reverse : a ≅ b → b ≅ a
  reverse {b = b} f = match (source f) (send f) (cover f) (recover f)
    λ x → trans (sym (retain f (source f x))) (cong (payload b) (cover f x))

  infixr 4 _then_
  _then_ : a ≅ b → b ≅ c → a ≅ c
  f then g = match (send g ∘ send f) (source f ∘ source g)
    (λ x → trans (cong (source f) (recover g (send f x))) (recover f x))
    (λ y → trans (cong (send g) (cover f (source g y))) (cover g y))
    (λ x → trans (retain g (send f x)) (retain f x))

  infixr 6 _both_
  _both_ : a ≅ b → c ≅ d → (a ∪ c) ≅ (b ∪ d)
  f both g = match
    (λ { (inl x) → inl (send f x) ; (inr y) → inr (send g y) })
    (λ { (inl x) → inl (source f x) ; (inr y) → inr (source g y) })
    (λ { (inl x) → cong inl (recover f x) ; (inr y) → cong inr (recover g y) })
    (λ { (inl x) → cong inl (cover f x) ; (inr y) → cong inr (cover g y) })
    (λ { (inl x) → retain f x ; (inr y) → retain g y })

  drop-empty : empty-inv ∪ a ≅ a
  drop-empty = match (λ { (inr x) → x }) inr
    (λ { (inr x) → refl }) (λ _ → refl)
    (λ { (inr x) → refl })

  assoc : (a ∪ b) ∪ c ≅ a ∪ b ∪ c
  assoc = match
    (λ { (inl (inl x)) → inl x ; (inl (inr y)) → inr (inl y) ; (inr z) → inr (inr z) })
    (λ { (inl x) → inl (inl x) ; (inr (inl y)) → inl (inr y) ; (inr (inr z)) → inr z })
    (λ { (inl (inl x)) → refl ; (inl (inr y)) → refl ; (inr z) → refl })
    (λ { (inl x) → refl ; (inr (inl y)) → refl ; (inr (inr z)) → refl })
    (λ { (inl (inl x)) → refl ; (inl (inr y)) → refl ; (inr z) → refl })

  exchange : a ∪ b ∪ c ≅ b ∪ a ∪ c
  exchange = match
    (λ { (inl x) → inr (inl x) ; (inr (inl y)) → inl y ; (inr (inr z)) → inr (inr z) })
    (λ { (inl x) → inr (inl x) ; (inr (inl y)) → inl y ; (inr (inr z)) → inr (inr z) })
    (λ { (inl x) → refl ; (inr (inl y)) → refl ; (inr (inr z)) → refl })
    (λ { (inl x) → refl ; (inr (inl y)) → refl ; (inr (inr z)) → refl })
    (λ { (inl x) → refl ; (inr (inl y)) → refl ; (inr (inr z)) → refl })

  entries : List Job → Inventory
  entries [] = empty-inv
  entries (x ∷ xs) = single x ∪ entries xs

  -- Operational transitions of a structured Task executor maintaining a
  -- LIFO stack of pending uninterruptible cleanups (`pending : List Job`),
  -- recording acquired resources (`acq`), released resources (`rel`), and
  -- ordered observable trace (`log`).
  data Exec : List Job → List Job → List Job → List Event → List Job → Set i where
    halt : ∀ {s} → Exec s [] [] [] s
    -- Normal `Bracket` resource acquisition registers its cleanup on top.
    acquire-ok : ∀ {s t acq rel log} (r : Job) →
                 Exec (r ∷ s) acq rel log t →
                 Exec s (r ∷ acq) rel (acquired r ∷ log) t
    -- Cancellation won before the host created the resource: 0 leaks.
    cancel-clean : ∀ {s t acq rel log} →
                   Exec s acq rel log t → Exec s acq rel log t
    -- Cancellation lost the race (`CancelOutcome.AlreadyCompleted`):
    -- the host created `r`, so the executor MUST register its cleanup.
    cancel-raced : ∀ {s t acq rel log} (r : Job) →
                   Exec (r ∷ s) acq rel log t →
                   Exec s (r ∷ acq) rel (acquired r ∷ log) t
    -- Uninterruptible `submit_cleanup` drains strictly from the top (LIFO).
    cleanup-top : ∀ {s t acq rel log} (r : Job) →
                  Exec s acq rel log t →
                  Exec (r ∷ s) acq (r ∷ rel) (released r ∷ log) t
    -- Advancing outer `next` is permitted only once the local cleanup stack
    -- for the exited `Bracket` or cancelled `Race` loser is empty.
    proceed-next : ∀ {t acq rel log} →
                   Exec [] acq rel log t →
                   Exec [] acq rel (continued ∷ log) t

  -- Exact 1-to-1 bijection between (pending ++ acquired) and (final ++ released).
  account : ∀ {s t acq rel log} → Exec s acq rel log t →
            entries s ∪ entries acq ≅ entries t ∪ entries rel
  account halt = unchanged
  account (acquire-ok r run) = exchange then reverse assoc then account run
  account (cancel-clean run) = account run
  account (cancel-raced r run) = exchange then reverse assoc then account run
  account (cleanup-top r run) = assoc then unchanged both account run then exchange
  account (proceed-next run) = account run

  -- Zero-leak theorem: every completed structured execution has a bijection
  -- between acquired resources and executed uninterruptible cleanups.
  zero-leaks : ∀ {acq rel log} → Exec [] acq rel log [] → entries acq ≅ entries rel
  zero-leaks run = reverse drop-empty then account run then drop-empty

  -- Numeric weight conservation (for any job weight function, e.g. const 1).
  module Count (weight : Job → ℕ) where
    sum : List Job → ℕ
    sum [] = zero
    sum (x ∷ xs) = weight x + sum xs

    conserved : ∀ {s t acq rel log} → Exec s acq rel log t →
                sum s + sum acq ≡ sum t + sum rel
    conserved halt = refl
    conserved (acquire-ok {s} {acq = acq} r run) =
      trans (+-swap (sum s) (weight r) (sum acq))
            (trans (sym (+-assoc (weight r) (sum s) (sum acq))) (conserved run))
    conserved (cancel-clean run) = conserved run
    conserved (cancel-raced {s} {acq = acq} r run) =
      trans (+-swap (sum s) (weight r) (sum acq))
            (trans (sym (+-assoc (weight r) (sum s) (sum acq))) (conserved run))
    conserved (cleanup-top {s} {t} {acq} {rel} r run) =
      trans (+-assoc (weight r) (sum s) (sum acq))
            (trans (cong (weight r +_) (conserved run))
                   (+-swap (weight r) (sum t) (sum rel)))
    conserved (proceed-next run) = conserved run

    balanced : ∀ {acq rel log} → Exec [] acq rel log [] → sum acq ≡ sum rel
    balanced = conserved

  -- Helper: atomic acquire-vs-cancel step over `CancelOutcome`.
  acquire-or-cancel : {S : Signature} {q : Command S} (to-job : Reply S q → Job)
                      (outcome : CancelOutcome S q) →
                      Σ (List Job) λ acq → Σ (List Job) λ rel → Σ (List Event) λ log →
                      Exec [] acq rel log [] × (entries acq ≅ entries rel)
  acquire-or-cancel to-job cancelled =
    [] , [] , [] , halt , unchanged
  acquire-or-cancel to-job (already-completed reply) =
    let r = to-job reply
        run = cancel-raced r (cleanup-top r halt)
    in (r ∷ []) , (r ∷ []) , (acquired r ∷ released r ∷ []) , run , zero-leaks run

-- Concrete scenario proofs matching `syntax/task.test.mjs`:
-- (1) Nested brackets drain in strict LIFO order before outer `next`.
-- (2) Race cancels loser, runs loser's cleanup to completion, THEN proceeds to `next`.
module Scenarios (outer inner loser : ℕ) where
  open Accounting ℕ

  nested-normal-log : List Event
  nested-normal-log =
    acquired outer ∷ acquired inner ∷ released inner ∷ released outer ∷ continued ∷ []

  nested-normal : Exec [] (outer ∷ inner ∷ []) (inner ∷ outer ∷ []) nested-normal-log []
  nested-normal =
    acquire-ok outer
      (acquire-ok inner
        (cleanup-top inner
          (cleanup-top outer
            (proceed-next halt))))

  nested-normal-balanced : entries (outer ∷ inner ∷ []) ≅ entries (inner ∷ outer ∷ [])
  nested-normal-balanced = zero-leaks nested-normal

  nested-cancelled-log : List Event
  nested-cancelled-log =
    acquired outer ∷ acquired inner ∷ released inner ∷ released outer ∷ []

  nested-cancelled : Exec [] (outer ∷ inner ∷ []) (inner ∷ outer ∷ []) nested-cancelled-log []
  nested-cancelled =
    acquire-ok outer
      (acquire-ok inner
        (cleanup-top inner
          (cleanup-top outer halt)))

  race-loser-cleanup-log : List Event
  race-loser-cleanup-log = acquired loser ∷ released loser ∷ continued ∷ []

  race-loser-cleanup : Exec [] (loser ∷ []) (loser ∷ []) race-loser-cleanup-log []
  race-loser-cleanup = cancel-raced loser (cleanup-top loser (proceed-next halt))

  race-loser-balanced : entries (loser ∷ []) ≅ entries (loser ∷ [])
  race-loser-balanced = zero-leaks race-loser-cleanup

-- ---------------------------------------------------------------------------
-- 3. LIFO draining of concrete `Cleanup S` stacks against a total `Host S`
-- ---------------------------------------------------------------------------
drain-stack : {S : Signature} → Host S → List (Cleanup S) → List (Command S)
drain-stack h [] = []
drain-stack h (c ∷ cs) = run-cleanup h c ++ drain-stack h cs

drain-lifo : {S : Signature} (h : Host S) (top-job bottom-job : Cleanup S) (rest : List (Cleanup S)) →
             drain-stack h (top-job ∷ bottom-job ∷ rest) ≡
             run-cleanup h top-job ++ (run-cleanup h bottom-job ++ drain-stack h rest)
drain-lifo h top-job bottom-job rest = refl

drain-push-then : {S : Signature} (h : Host S) (a b : Cleanup S) (cs : List (Cleanup S)) →
                  drain-stack h ((a thenᶜ b) ∷ cs) ≡
                  run-cleanup h a ++ (run-cleanup h b ++ drain-stack h cs)
drain-push-then h a b cs =
  trans (cong (_++ drain-stack h cs) (run-cleanup-then h a b))
        (++-assoc (run-cleanup h a) (run-cleanup h b) (drain-stack h cs))
