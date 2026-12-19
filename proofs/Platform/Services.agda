{-# OPTIONS --safe --without-K #-}

module Platform.Services where

open import Foundation
open import Task.Tree using (Signature; signature; Command; Reply; Host; _⊕_)
open import Task.Structured using (Task; Cleanup; request-then; task-request; race-pair; all-list;
                                   sequential; cleanup-request; with-resource)
open import Task.Resumption using (Handler)
import Task.Race as Race

-- An All group can receive replies in any permutation of its input.
-- An observation fixes a reply per occurrence, even when two requests
-- are equal and the host returns different data. No sorting by request.
module Batch (S : Signature) (A : Set) where
  record Entry : Set where
    constructor entry
    field
      q : Command S
      project : Reply S q → A
      answer : Reply S q

  result : Entry → A
  result (entry _ f r) = f r

  job : Entry → Task S A
  job (entry q f _) = request-then S q (λ r → Task.done (f r))

  -- Remove exactly the arriving position from the waiting list and
  -- restore the mapped reply to that position in the final result.
  data Arrival : List Entry → List Entry → List A → List A → Set where
    first : ∀ {e es vs} → Arrival (e ∷ es) es (result e ∷ vs) vs
    later : ∀ {e es rest v vs ws} → Arrival es rest vs ws →
            Arrival (e ∷ es) (e ∷ rest) (v ∷ vs) (v ∷ ws)

  data Collect : List Entry → List A → Set where
    empty : Collect [] []
    receive : ∀ {es rest vs ws} → Arrival es rest vs ws → Collect rest ws → Collect es vs

  restore : ∀ {es rest vs ws} → Arrival es rest vs ws →
            ws ≡ map result rest → vs ≡ map result es
  restore first eq = cong (_ ∷_) eq
  restore (later a) refl = cong (_ ∷_) (restore a refl)

  in-order : ∀ {es vs} → Collect es vs → vs ≡ map result es
  in-order empty = refl
  in-order (receive a rest) = restore a (in-order rest)

  -- There is a schedule for every input, including the empty group.
  collect : (es : List Entry) → Collect es (map result es)
  collect [] = empty
  collect (e ∷ es) = receive first (collect es)

  -- For replies obtained from the same pure host this coincides with
  -- Task.Structured.sequential, independent of the order of arrivals.
  data Consistent (h : Host S) : List Entry → Set where
    none : Consistent h []
    add : ∀ {es q f} → Consistent h es → Consistent h (entry q f (h q) ∷ es)

  simulate : ∀ {h es} → Consistent h es →
             map result es ≡ sequential h (all-list (map job es))
  simulate none = refl
  simulate (add rest) = cong (_ ∷_) (simulate rest)

  correct : ∀ {h es vs} → Consistent h es → Collect es vs →
            vs ≡ sequential h (all-list (map job es))
  correct consistent schedule = trans (in-order schedule) (simulate consistent)

-- The platform chooses a single protocol. A tagged sum is one way for
-- its ordinary Spore declarations to keep the service indices disjoint.
module Together (S T : Signature) where
  U = S ⊕ T

  dispatch : Host S → Host T → Host U
  dispatch f g (inl q) = f q
  dispatch f g (inr p) = g p

  distinct : (q : Command S) (p : Command T) →
             ¬ (_≡_ {A = Command U} (inl q) (inr p))
  distinct q p ()

  left : (q : Command S) → Task U (Reply S q)
  left q = task-request U (inl q)

  right : (p : Command T) → Task U (Reply T p)
  right p = task-request U (inr p)

  -- One bracket can acquire on one service, use another and send
  -- the original resource to release, without a nested task.run.
  scoped : (q : Command S) (p : Command T) → (Reply S q → Command S) → Task U (Reply T p)
  scoped q p close = with-resource (inl q) (λ _ → right p)
                                  (λ x → cleanup-request U (inl (close x)))

  module Pair (q : Command S) (p : Command T) where
    Choice = Reply S q ⊎ Reply T p
    competition : Task U Choice
    competition = race-pair (left q) (right p)

    -- All requires a common result type but not a common reply type.
    batch : ∀ {A : Set} → (Reply S q → A) → (Reply T p → A) → Task U (List A)
    batch f g = all-list
      (request-then U (inl q) (λ x → Task.done (f x)) ∷
       request-then U (inr p) (λ y → Task.done (g y)) ∷ [])

    ordered : ∀ {A : Set} (s : Host S) (t : Host T) (f : Reply S q → A) (g : Reply T p → A) →
              sequential (dispatch s t) (batch f g) ≡ f (s q) ∷ g (t p) ∷ []
    ordered s t f g = refl

    -- A two-way All frontier may receive the replies in either order.
    -- The remaining reply changes type according to the first arrival.
    Later : Choice → Set
    Later (inl _) = Reply T p
    Later (inr _) = Reply S q

    gather : ∀ {A : Set} → (Reply S q → A) → (Reply T p → A) →
             (first : Choice) → Later first → List A
    gather f g (inl x) y = f x ∷ g y ∷ []
    gather f g (inr y) x = f x ∷ g y ∷ []

    reverse-arrival : ∀ {A : Set} (s : Host S) (t : Host T) (f : Reply S q → A) (g : Reply T p → A) →
      gather f g (inr (t p)) (s q) ≡ sequential (dispatch s t) (batch f g)
    reverse-arrival s t f g = sym (ordered s t f g)

    -- Use the shared race frontier. Its two answers have exactly the
    -- respective service types, even while waiting for late cleanup.
    module R = Race.Frontier U Choice
    module Contest (State : Set) (host : Handler R.Driver State)
                   (release₁ : Reply S q → Cleanup U) (release₂ : Reply T p → Cleanup U) where
      module Proof = R.Proof State host
      module E = Proof.E
      l = R.pending (inl q) inl release₁
      r = R.pending (inr p) inr release₂

      left-won : (x : Reply S q) → ∀ {i s out} →
                 E.Finishes (E.active i (R.win l x r) s) out → E.value out ≡ inl x
      left-won x = Proof.winner l x r

      right-won : (y : Reply T p) → ∀ {i s out} →
                  E.Finishes (E.active i (R.win r y l) s) out → E.value out ≡ inr y
      right-won y = Proof.winner r y l

-- The buffer/clock example reuses exactly the handle and byte models,
-- with no process launch or thread operations in the platform contract.
module MemoryClock where
  open import Platform.Resources using (Handle; HandleResult)
  open import Platform.Encoding using (Byte)

  data Operation : Set where
    allocate : List Byte → Operation
    read close : Handle → Operation

  Response : Operation → Set
  Response (allocate _) = Handle
  Response (read _) = HandleResult (List Byte)
  Response (close _) = HandleResult ⊤

  Memory = signature Operation Response
  Clock = signature ⊤ (λ _ → ℕ)
  module Services = Together Clock Memory

  race-read : (h : Handle) → Task Services.U (ℕ ⊎ HandleResult (List Byte))
  race-read h = Services.Pair.competition tt (read h)

  -- A fixed schedule for the Rust example. The scheduler chooses the
  -- right stale read before the losing tick, then commits the All pair
  -- in reverse order. Events below are host calls, not submissions.
  module Example where
    open import Arithmetic.Natural using (below-sum; bottom; ≤-refl)
    open import Platform.Resources using (address; handle; pin; stale-handle; ok; first; module Slot)
    open import Platform.Bytes using (pack; unpack; list-roundtrip)
    a = address 0 0 0
    open Slot a
    old = handle a 0
    current = handle a 1
    payload : List Byte
    payload = (20 , below-sum 20 235) ∷ (0 , bottom) ∷ (255 , ≤-refl _) ∷ []
    module Pair = Together.Pair Memory Clock (read current) tt

    head : HandleResult (List Byte) → ℕ
    head (ok ((n , _) ∷ _)) = n
    head _ = 0

    score : List ℕ → ℕ
    score [] = 0
    score (x ∷ xs) = x + 100 * score xs

    result = score (Pair.gather head id (inr 3) (ok (unpack (pack payload))))

    data Label : Set where
      opened closed stale tick success : Label

    data Call : Set where
      create-buffer : Handle → Call
      destroy-buffer : Handle → Call
      request : Handle → Call
      clock : Call

    data Journal : State → List Call → List Label → State → Set where
      end : ∀ {s} → Journal s [] [] s
      new : ∀ {s h r cs es t} → Step s (create h) r → Journal r cs es t →
            Journal s (create-buffer h ∷ cs) (opened ∷ es) t
      dispose-buffer : ∀ {s h r u cs es t} → Step s (begin-close h) r → Step r (dispose h) u →
                       Journal u cs es t → Journal s (destroy-buffer h ∷ cs) (closed ∷ es) t
      denied-read : ∀ {s h cs es t} → use s h ≡ stale-handle → Journal s cs es t →
                    Journal s (request h ∷ cs) (stale ∷ es) t
      get : ∀ {s h l r u cs es t} → Step s (acquire h l) r → Step r (relinquish l) u →
            Journal u cs es t → Journal s (request h ∷ cs) (success ∷ es) t
      now : ∀ {s cs es t} → Journal s cs es t → Journal s (clock ∷ cs) (tick ∷ es) t

    calls = create-buffer old ∷ destroy-buffer old ∷ request old ∷ create-buffer current ∷
            request old ∷ clock ∷ request current ∷ destroy-buffer current ∷ []

    Verified : ℕ → List Label → List ℕ → Set
    Verified n log bytes = Journal (vacant 0) calls log (vacant 2) ×
                          (map fst (unpack (pack payload)) ≡ bytes) × (result ≡ n)

    verify : ∀ {n log bytes} →
      (opened ∷ closed ∷ stale ∷ opened ∷ stale ∷ tick ∷ success ∷ closed ∷ []) ≡ log →
      map fst payload ≡ bytes → result ≡ n → Verified n log bytes
    verify refl eq answer =
      new allocate (dispose-buffer revoke release
        (denied-read refl (new allocate (denied-read refl
          (now (get admit (done first) (dispose-buffer revoke release end))))))) ,
      trans (cong (map fst) (list-roundtrip payload)) eq , answer
