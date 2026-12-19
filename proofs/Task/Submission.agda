{-# OPTIONS --safe --without-K #-}

module Task.Submission where

open import Foundation
open import Arithmetic.Natural using (_<_; ≤-refl; ≤-step; strict)
open import Task.Tree using (Protocol; Command; Reply)

-- A logical owner and execution epoch distinguish independent allocators.
-- A single instance-wide increasing counter can also span several runs.
record Key : Set where
  constructor key
  field
    owner epoch serial : ℕ
open Key public

data Mode : Set where
  ordinary acquisition cleanup : Mode

data Cancellable : Mode → Set where
  stop-request : Cancellable ordinary
  stop-acquire : Cancellable acquisition

uninterruptible : ¬ Cancellable cleanup
uninterruptible ()

-- Lookup at an unbounded serial. No decidable equality on requests or
-- their dependent replies is needed, including requests with closures.
private
  variable
    a : Level
    X : Set a

put : (ℕ → X) → ℕ → X → ℕ → X
put f zero x zero = x
put f zero x (suc k) = f (suc k)
put f (suc j) x zero = f zero
put f (suc j) x (suc k) = put (f ∘ suc) j x k

written : (f : ℕ → X) (j : ℕ) (x : X) → put f j x j ≡ x
written f zero x = refl
written f (suc j) x = written (f ∘ suc) j x

untouched : (f : ℕ → X) (j : ℕ) (x : X) (k : ℕ) → ¬ (k ≡ j) → put f j x k ≡ f k
untouched f zero x zero neq = abort (neq refl)
untouched f zero x (suc k) neq = refl
untouched f (suc j) x zero neq = refl
untouched f (suc j) x (suc k) neq = untouched (f ∘ suc) j x k (neq ∘ cong suc)

module Ledger {u v} (S : Protocol u v) (instance-id run-id : ℕ) where
  record Ticket : Set u where
    constructor ticket
    field
      identity : Key
      request : Command S
  open Ticket public

  index : Ticket → ℕ
  index = serial ∘ identity

  data Slot : Set (u ⊔ v) where
    live : Mode → Command S → Slot
    buffered : Mode → (q : Command S) → Reply S q → Slot
    retired : Slot

  record State : Set (u ⊔ v) where
    constructor table
    field
      fresh : ℕ
      at : ℕ → Slot
  open State public

  empty : State
  empty = table 0 (λ _ → retired)

  issue : State → Command S → Ticket
  issue s q = ticket (key instance-id run-id (fresh s)) q

  register : State → Mode → Command S → State
  register s m q = table (suc (fresh s)) (put (at s) (fresh s) (live m q))

  -- Only a ticket from this run with the original request can address its
  -- live continuation. The serial is below the next allocation even when
  -- another identical request is already waiting.
  Active : State → Ticket → Mode → Set (u ⊔ v)
  Active s t m = (owner (identity t) ≡ instance-id) × (epoch (identity t) ≡ run-id) ×
                 (index t < fresh s) × (at s (index t) ≡ live m (request t))

  registered : ∀ s m q → Active (register s m q) (issue s q) m
  registered s m q = refl , refl , ≤-refl _ , written (at s) (fresh s) _

  foreign : ∀ {s t m} → ¬ (owner (identity t) ≡ instance-id) → ¬ Active s t m
  foreign bad ok = bad (fst ok)

  another-run : ∀ {s t m} → ¬ (epoch (identity t) ≡ run-id) → ¬ Active s t m
  another-run bad ok = bad (fst (snd ok))

  distinct : ∀ s m q r → ¬ (identity (issue s q) ≡ identity (issue (register s m q) r))
  distinct s m q r eq = strict (subst (fresh s <_) (sym (cong serial eq)) (≤-refl _))

  -- Equality of the issued identities is enough for *live* entries.
  -- In particular, the event can feed the continuation at the original
  -- index without comparing commands or assuming a constant reply type.
  same-request : ∀ {s t u m n} → Active s t m → Active s u n →
                 identity t ≡ identity u → request t ≡ request u
  same-request {s} (_ , _ , _ , l) (_ , _ , _ , r) eq =
    inject (trans (sym l) (trans (cong (at s ∘ serial) eq) r))
    where
    inject : ∀ {x y p q} → live x p ≡ live y q → p ≡ q
    inject refl = refl

  deliver : ∀ {s t u m n} → Active s t m → Active s u n → identity t ≡ identity u →
            Reply S (request u) → Reply S (request t)
  deliver {s} {t} {u} before event eq =
    subst (Reply S) (sym (same-request {s} {t} {u} before event eq))

  -- Even an identical concurrent request gets a separate live slot.
  keeps-active : ∀ {s t m} → Active s t m → ∀ n q → Active (register s n q) t m
  keeps-active {s} {t} (o , e , lt , ok) n q =
    o , e , ≤-step lt , trans (untouched (at s) (fresh s) (live n q) (index t) neq) ok
    where
    neq : ¬ (index t ≡ fresh s)
    neq eq = strict (subst (_< fresh s) eq lt)

  -- A completion, a buffered reply and an atomic cancellation are the
  -- three competitors for the same live entry. Replies are already in
  -- the fibre of the original request, even on the cancellation path.
  data Claim (m : Mode) (q : Command S) : Set v where
    complete hold : Reply S q → Claim m q
    cancelled : Cancellable m → Claim m q
    already : Cancellable m → Reply S q → Claim m q

  outcome : ∀ {m q} → Claim m q → Slot
  outcome {m} {q} (hold r) = buffered m q r
  outcome (complete _) = retired
  outcome (cancelled _) = retired
  outcome (already _ _) = retired

  update : State → Ticket → Slot → State
  update s t x = table (fresh s) (put (at s) (index t) x)

  Held : State → (t : Ticket) → (m : Mode) → Reply S (request t) → Set (u ⊔ v)
  Held s t m r = (owner (identity t) ≡ instance-id) × (epoch (identity t) ≡ run-id) ×
                 (index t < fresh s) × (at s (index t) ≡ buffered m (request t) r)

  data Step (s : State) : State → Set (u ⊔ v) where
    submit : ∀ m q → Step s (register s m q)
    take : ∀ t m → Active s t m → (c : Claim m (request t)) → Step s (update s t (outcome c))
    drain : ∀ t m r → Held s t m r → Step s (update s t retired)

  data Steps (s : State) : State → Set (u ⊔ v) where
    stay : Steps s s
    more : ∀ {r z} → Step s r → Steps r z → Steps s z

  -- The first boundary excludes a second claim. The stronger boundary
  -- also excludes a second delivery of a buffered value.
  data Boundary : Set where
    claimed delivered : Boundary

  data Past : Boundary → Slot → Set (u ⊔ v) where
    finished : ∀ {b} → Past b retired
    saved : ∀ {m q r} → Past claimed (buffered m q r)

  Locked : Boundary → State → Ticket → Set (u ⊔ v)
  Locked b s t = (index t < fresh s) × Past b (at s (index t))

  past-outcome : ∀ {m q} (c : Claim m q) → Past claimed (outcome c)
  past-outcome (hold _) = saved
  past-outcome (complete _) = finished
  past-outcome (cancelled _) = finished
  past-outcome (already _ _) = finished

  never-live : ∀ {b m q} → ¬ Past b (live m q)
  never-live ()

  no-claim : ∀ {b s t m} → Locked b s t → ¬ Active s t m
  no-claim {b} (_ , past) (_ , _ , _ , eq) = never-live (subst (Past b) eq past)

  no-drain : ∀ {s t m r} → Locked delivered s t → ¬ Held s t m r
  no-drain (_ , past) (_ , _ , _ , eq) with subst (Past delivered) eq past
  ... | ()

  -- Writing a terminal status cannot invalidate a pre-existing boundary.
  overwrite : (f : ℕ → Slot) (j k : ℕ) (x : Slot) {b : Boundary} →
              Past b (f k) → Past b x → Past b (put f j x k)
  overwrite f zero zero x _ p = p
  overwrite f zero (suc k) x p _ = p
  overwrite f (suc j) zero x p _ = p
  overwrite f (suc j) (suc k) x p r = overwrite (f ∘ suc) j k x p r

  preserved : ∀ {b s s′ t} → Locked b s t → Step s s′ → Locked b s′ t
  preserved {b} {s} {t = t} (lt , past) (submit m q) =
    ≤-step lt , subst (Past b) (sym unchanged) past
    where
    unequal : ¬ (index t ≡ fresh s)
    unequal eq = strict (subst (_< fresh s) eq lt)
    unchanged = untouched (at s) (fresh s) (live m q) (index t) unequal
  preserved {b} {s} {t = t} (lt , past) (take w m (_ , _ , _ , ok) c) =
    lt , subst (Past b) (sym (untouched (at s) (index w) (outcome c) (index t) unequal)) past
    where
    unequal : ¬ (index t ≡ index w)
    unequal eq = never-live (subst (Past b) (trans (cong (at s) eq) ok) past)
  preserved {s = s} {t = t} (lt , past) (drain w _ _ _) =
    lt , overwrite (at s) (index w) (index t) retired past finished

  permanent : ∀ {b s s′ t} → Locked b s t → Steps s s′ → Locked b s′ t
  permanent p stay = p
  permanent {b} {t = t} p (more step rest) =
    permanent {b} {t = t} (preserved {b} {t = t} p step) rest

  once : ∀ {s s′ t m m′} → Active s t m → (c : Claim m (request t)) →
         Steps (update s t (outcome c)) s′ → ¬ Active s′ t m′
  once {s} {s′} {t} (_ , _ , lt , _) c rest =
    no-claim {claimed} {s′} {t} (permanent {claimed} {update s t (outcome c)} {t = t}
      (lt , subst (Past claimed) (sym (written (at s) (index t) (outcome c))) (past-outcome c)) rest)

  stored : ∀ {s t m} → Active s t m → (r : Reply S (request t)) →
           Held (update s t (buffered m (request t) r)) t m r
  stored {s} {t} (o , e , lt , _) _ = o , e , lt , written (at s) (index t) _

  drain-once : ∀ {s s′ t m r m′ r′} → Held s t m r →
               Steps (update s t retired) s′ → ¬ Held s′ t m′ r′
  drain-once {s} {s′} {t} (_ , _ , lt , _) rest =
    no-drain {s′} {t} (permanent {delivered} {update s t retired} {t = t}
      (lt , subst (Past delivered) (sym (written (at s) (index t) retired)) finished) rest)

  -- A buffered acquisition has already committed. The two ways of
  -- unwinding it agree on the exact resource delivered to release.
  release-on-stop : ∀ {q} → Claim acquisition q → List (Reply S q)
  release-on-stop (cancelled _) = []
  release-on-stop (already _ r) = r ∷ []
  release-on-stop (hold r) = r ∷ []
  release-on-stop (complete r) = r ∷ []

  same-debt : ∀ {q} (r : Reply S q) →
              (release-on-stop {q} (hold r) ≡ r ∷ []) ×
              (release-on-stop {q} (already stop-acquire r) ≡ r ∷ [])
  same-debt _ = refl , refl

-- Two reads of the same request. Only the current ticket may carry a
-- second reply. The issuer cannot infer whether the host data changed.
module Reads where
  open import Task.Tree using (Signature; signature)
  protocol : Signature
  protocol = signature ℕ (λ _ → ℕ)
  open Ledger protocol 0 0

  first = issue empty 1
  waiting = register empty ordinary 1
  first-done = update waiting first (outcome {ordinary} {1} (complete 10))
  second = issue first-done 1
  waiting-again = register first-done ordinary 1

  stale : ¬ Active waiting-again first ordinary
  stale = once {waiting} {waiting-again} {first} {ordinary} {ordinary}
    (registered empty ordinary 1) (complete 10) (more (submit ordinary 1) stay)

  Verified : ℕ → ℕ → ℕ → Set
  Verified expected x y = (10 ≡ x) × (expected ≡ y) ×
    Active waiting first ordinary × (¬ Active waiting-again first ordinary) ×
    Active waiting-again second ordinary ×
    Step waiting-again (update waiting-again second (outcome {ordinary} {1} (complete y)))

  verify : ∀ {n x y} → 10 ≡ x → n ≡ y → Verified n x y
  verify {n} refl refl =
    refl , refl , registered empty ordinary 1 , stale , registered first-done ordinary 1 ,
    take second ordinary (registered first-done ordinary 1) (complete n)
