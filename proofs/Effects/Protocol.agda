{-# OPTIONS --safe --without-K #-}

module Effects.Protocol where

open import Foundation
open import Effects.Tree
open import Effects.Handler
open import Effects.Cleanup
import Effects.Ownership
import Effects.Occurrences

-- A policy gives each *activation* its own answer type, the environment
-- of its arms and the code actually installed there. A host that always
-- answers is represented by an immediate tail resumption.
record Policy (S : Signature) : Set₁ where
  field
    Result : ℕ → Set
    site : ℕ → Site
    outside-of : ℕ → Routes S
    installed : (n : ℕ) → Arms S S (Result n)
open Policy public

private
  variable
    S : Signature
    P : Policy S

module Verify {S : Signature} (P : Policy S) where
  Body : ℕ → Command S → Set
  Body n q = Tree S (Decision S (Reply S q) (Result P n))

  -- The indices force the selected provider to be the one at the
  -- saved destination. The plan of every nested consultation must be
  -- justified by the actual arm, not by some value of the right type.
  data Answers : ∀ n q → Body n q → Plan S (Reply S q) → Set where
    reply : ∀ {n q} (r : Reply S q) (k : Result P n → Tree S (Result P n)) →
            site P n ≡ surviving → Answers n q (done (resume r k)) (supply r)
    release : ∀ {n q} (r : Reply S q) →
              site P n ≡ unwinding → Answers n q (done (resume r done)) (supply r)
    before : ∀ {n q c} {k : Reply S c → Body n q} {p ps} →
             Answers (outside-of P n c) c (installed P (outside-of P n c) c) p →
             ((r : Reply S c) → Answers n q (k r) (ps r)) →
             Answers n q (ask c k) (consult (outside-of P n c) c p ps)

  exact : Contract S
  exact n q p = Answers n q (installed P n q) p

  authorization : ∀ {n q t p} → Answers n q t p → Authorized exact p
  authorization (reply r k _) = value r
  authorization (release r _) = value r
  authorization (before cert ks) = service cert (authorization cert) (λ r → authorization (ks r))

  responds : ∀ {n q t p} → Answers n q t p → Responds (site P n) t
  responds (reply r k e) rewrite e = outside r k
  responds (release r e) rewrite e = tail r
  responds (before {n} {c = c} {p = p} cert ks) =
    pre c (outside-of P n c) p (λ r → responds (ks r))

  -- Replay only the actually supplied replies. The relation ends at
  -- the unique call to resume, before the continuation's result exists.
  data Reaches (n : ℕ) (q : Command S) :
               Body n q → Plan S (Reply S q) → (Result P n → Tree S (Result P n)) → Set where
    ready : ∀ {r after} → Reaches n q (done (resume r after)) (supply r) after
    next : ∀ {c p ps after} {k : Reply S c → Body n q} →
           exact (outside-of P n c) c p →
           Reaches n q (k (deliver p)) (ps (deliver p)) after →
           Reaches n q (ask c k) (consult (outside-of P n c) c p ps) after

  Post : (n : ℕ) → (Result P n → Tree S (Result P n)) → Set
  Post n k = site P n ≡ unwinding → (x : Result P n) → k x ≡ done x

  progress : ∀ {n q t p} → Answers n q t p →
             Σ (Result P n → Tree S (Result P n)) λ after → Reaches n q t p after × Post n after
  progress (reply r k e) = k , ready , λ u → abort (separate (trans (sym e) u))
    where
      separate : ¬ (surviving ≡ unwinding)
      separate ()
  progress (release r _) = done , ready , λ _ _ → refl
  progress (before {p = p} cert ks) with progress (ks (deliver p))
  ... | after , reach , post = after , next cert reach , post

  -- The plan determines the reply without running the post-resumption
  -- suffix. Thus the suffix need not produce an unreachable normal value.
  count : ∀ {n q t p after} → Reaches n q t p after → ℕ
  count ready = 1
  count (next _ h) = count h

  exactly-one : ∀ {n q t p after} (run : Reaches n q t p after) → count run ≡ 1
  exactly-one ready = refl
  exactly-one (next _ h) = exactly-one h

  -- Computing the prefix with any admissible provider reaches this same
  -- decision. Only the chosen path needs an actual host response.
  data Replay {A : Set} (ρ : Routes S) : Tree S A → List (Address S) → A → Set where
    finish : (a : A) → Replay ρ (done a) [] a
    consult-at : ∀ {c p tail a} {k : Reply S c → Tree S A} →
                 exact (ρ c) c p → Replay ρ (k (deliver p)) tail a →
                 Replay ρ (ask c k) ((ρ c , c) ∷ (events p ++ tail)) a

  replay : ∀ {n q t p after} → Reaches n q t p after →
           Replay (outside-of P n) t (events p) (resume (deliver p) after)
  replay ready = finish _
  replay (next cert h) = consult-at cert (replay h)

  -- Protect a program through the complete request tree, including
  -- branches that return different values or have no reply at all.
  data Safe {A : Set} (ρ : Routes S) : Tree S A → Set where
    end : (a : A) → Safe ρ (done a)
    call : ∀ {q p} {k : Reply S q → Tree S A} →
           exact (ρ q) q p → ((r : Reply S q) → Safe ρ (k r)) → Safe ρ (ask q k)

  protect : ∀ {A : Set} {ρ : Routes S} {t : Tree S A} → Safe ρ t → Protected ρ t
  protect (end a) = pure a
  protect (call {q} {p} _ k) = request-ok q p (λ r → protect (k r))

  safe-plan : ∀ {A : Set} {ρ : Routes S} {t : Tree S A} (ok : Safe ρ t) →
              Authorized exact (plan (protect ok))
  safe-plan (end a) = value a
  safe-plan (call cert k) = service cert (authorization cert) (λ r → safe-plan (k r))

  perform : ∀ {A : Set} {ρ : Routes S} {t : Tree S A} (ok : Safe ρ t) →
            Replay ρ t (events (plan (protect ok))) (deliver (plan (protect ok)))
  perform (end a) = finish a
  perform (call {p = p} cert k) = consult-at cert (perform (k (deliver p)))

  record Registration : Set where
    constructor register
    field
      ticket : ℕ
      routes : Routes S
      action : Tree S ⊤
      checked : Safe routes action

  module Machine = Effects.Ownership Registration

  open Registration
  open Machine using (Stack; Drain; order; Execution)

  evidence : (r : Registration) → Job S
  evidence r = deferred (ticket r) (routes r) (action r) (protect (checked r))

  data Log : List Registration → List (ℕ × List (Address S)) → Set where
    empty : Log [] []
    fire : ∀ {r rs log es} → Replay (routes r) (action r) es tt → Log rs log →
           Log (r ∷ rs) ((ticket r , es) ∷ log)

  trace : Registration → ℕ × List (Address S)
  trace r = Closing.perform S (evidence r)

  executed : (rs : List Registration) → Log rs (map trace rs)
  executed [] = empty
  executed (r ∷ rs) = fire (perform (checked r)) (executed rs)

  -- Combining the stack and the reply interpreter. The log of any
  -- complete unwind consists of actual replays at the original routes.
  discharge : ∀ {s rs} → Drain s rs →
              Execution s [] rs Machine.end × Log rs (map trace (order s))
  discharge {s} {rs} h =
    Machine.drain-executes h , subst (λ xs → Log rs (map trace xs)) (Machine.exact h) (executed rs)

  module Occurs = Effects.Occurrences Registration

  -- Every individual registration corresponds to exactly one start and
  -- has exactly the same captured action and destinations there. In
  -- particular equality of two trace payloads cannot merge occurrences.
  replay-all : ∀ {rs ds} → Execution Machine.end rs ds Machine.end →
               (Occurs.entries rs Occurs.≅ Occurs.entries ds) × Log ds (map trace ds)
  replay-all {ds = ds} h = Occurs.complete h , executed ds

  event-of : ∀ {rs ds} (h : Execution Machine.end rs ds Machine.end)
             (p : Occurs.Position (Occurs.entries rs)) →
             trace (Occurs.payload (Occurs.entries ds) (Occurs.send (Occurs.complete h) p))
               ≡ trace (Occurs.payload (Occurs.entries rs) p)
  event-of h p = cong trace (Occurs.retain (Occurs.complete h) p)

  module Tickets (weight : Registration → ℕ) where
    open Machine.Count weight renaming (count to occurrences)
    completed-once : ∀ {rs ds} → Execution Machine.end rs ds Machine.end → occurrences rs ≡ 1 →
                     (occurrences ds ≡ 1) × Log ds (map trace ds)
    completed-once {ds = ds} h once = exactly-once h once , executed ds


-- No global Host assumption. The other operations of a handler can
-- abort as long as the cleanup never reaches them. In particular a
-- provider with an infinite chain of preceding requests is not a proof.
module Examples where
  data Op : Set where flush prepare stop-now : Op
  console : Signature
  console = signature Op (λ _ → ⊤)

  arms : ℕ → Arms console console ⊥
  arms zero flush = ask prepare (λ _ → done (resume tt done))
  arms zero prepare = ask prepare (λ _ → done (resume tt done))
  arms zero stop-now = ask stop-now (λ _ → done (resume tt done))
  arms (suc n) flush = ask flush (λ _ → done (resume tt done))
  arms (suc n) prepare = done (resume tt done)
  arms (suc n) stop-now = ask stop-now (λ _ → done (resume tt done))

  outer : ℕ → Routes console
  outer zero _ = 1
  outer (suc n) _ = suc n

  policy : Policy console
  policy = record
    { Result = λ _ → ⊥
    ; site = λ _ → unwinding
    ; outside-of = outer
    ; installed = arms
    }

  module V = Verify policy

  nested-ok : V.exact 0 flush (consult 1 prepare (supply tt) supply)
  nested-ok = V.before (V.release tt refl) (λ _ → V.release tt refl)

  cleanup : V.Safe (λ _ → 0) (request console flush)
  cleanup = V.call nested-ok V.end

  finite-log : events (plan (V.protect cleanup)) ≡ (0 , flush) ∷ (1 , prepare) ∷ []
  finite-log = refl

  -- Same source label, different activation. A tail-resumption written
  -- after an identical request cannot certify its own precondition.
  cyclic : ∀ {p} → ¬ V.exact 1 flush p
  cyclic (V.before cert _) = cyclic cert

  unavailable : ¬ V.Safe (λ _ → 1) (request console flush)
  unavailable (V.call cert _) = cyclic cert

  -- A syntactic resumption with a suffix is invalid during unwind,
  -- even in the absence of any further external requests.
  reads-normal-result : Policy console
  reads-normal-result = record
    { Result = λ _ → ℕ
    ; site = λ _ → unwinding
    ; outside-of = outer
    ; installed = λ _ _ → done (resume tt (λ x → done (suc x)))
    }

  module Invalid = Verify reads-normal-result

  not-tail : ∀ {p} → ¬ Invalid.exact 0 flush p
  not-tail cert = absurd (tail-only (Invalid.responds cert) 0)
    where
      absurd : ¬ (done {S = console} 1 ≡ done 0)
      absurd ()

  may-abort : Policy console
  may-abort = record
    { Result = λ _ → ⊤
    ; site = λ _ → surviving
    ; outside-of = outer
    ; installed = λ where
        _ stop-now → done (stop tt)
        _ _ → done (resume tt done)
    }

  module Outside = Verify may-abort

  permitted : Outside.Safe (λ _ → 0) (request console flush)
  permitted = Outside.call (Outside.reply tt done refl) Outside.end

  forbidden : ¬ Outside.Safe (λ _ → 0) (request console stop-now)
  forbidden (Outside.call () _)

-- The same callback interface can be implemented with an ordinary
-- request or with a finalizer. An aborting provider is admissible in
-- the first use. No interpretation of a mandatory answer makes it
-- admissible in the second. The label and reply type alone are identical.
module Interface where
  flush : Signature
  flush = signature ⊤ (λ _ → ⊤)

  ordinary : Tree (flush ⊕ ∅) ℕ
  ordinary = ask (inl tt) (λ _ → done 1)

  stop-here : Arms flush ∅ ℕ
  stop-here _ = done (stop 0)

  ordinary-exit : run (handle done stop-here ordinary) ≡ 0
  ordinary-exit = refl

  data Use : Set where regular required : Use

  -- Forget the marker distinguishing a finalizer. Even the entire
  -- ordinary request tree, including its return value, now coincides.
  forget : Use → Tree (flush ⊕ ∅) ℕ
  forget regular = ordinary
  forget required = done 1 >>= λ n → ask (inl tt) (λ _ → done n)

  Allowed : Use → Set
  Allowed regular = run (handle done stop-here ordinary) ≡ 0
  Allowed required = Responds surviving (stop-here tt)

  -- A summary that sees only that row cannot be simultaneously exact
  -- for the ordinary use and safe for the cleanup use.
  insufficient : (decide : Tree (flush ⊕ ∅) ℕ → Set) →
                 (∀ u → Allowed u → decide (forget u)) →
                 (∀ u → decide (forget u) → Allowed u) → ⊥
  insufficient decide complete safe = cannot-abort (safe required (complete regular ordinary-exit))
