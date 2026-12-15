{-# OPTIONS --safe --without-K #-}

module Effects.Cleanup where

open import Foundation
open import Effects.Tree hiding (reply)
open import Effects.Handler
import Effects.Ownership

private
  variable
    i j : Level
    A : Set i
    B : Set j
    S : Signature
    R : Set

-- A dispatch event includes the activation that must answer it.
Address : Signature → Set
Address S = ℕ × Command S

Routes : Signature → Set
Routes S = Command S → ℕ

-- A finite derivation for all requests made before delivering a reply.
-- Each child supplies the exact fibre of the request it services.
data Plan (S : Signature) (A : Set i) : Set i where
  supply : A → Plan S A
  consult : (id : ℕ) (q : Command S) → Plan S (Reply S q) →
            (Reply S q → Plan S A) → Plan S A

deliver : Plan S A → A
deliver (supply a) = a
deliver (consult _ _ p k) = deliver (k (deliver p))

events : Plan S A → List (Address S)
events (supply a) = []
events (consult id q p k) = (id , q) ∷ (events p ++ events (k (deliver p)))

-- In particular no provider can discharge the obligation of an
-- unanswerable request, even with arbitrarily many nested providers.
no-provider : Plan S ⊥ → ⊥
no-provider = deliver

data Site : Set where surviving unwinding : Site

-- The suffix of an unwinding provider is syntactically the identity.
-- A surviving one may still compute after the reply.
data Responds {j} {S : Signature} {B : Set j} {R : Set} :
              Site → Tree S (Decision S R B) → Set j where
  outside : (r : R) (k : B → Tree S B) → Responds surviving (done (resume r k))
  tail : (r : R) → Responds unwinding (done (resume r done))
  pre : ∀ {site} (q : Command S) {k : Reply S q → Tree S (Decision S R B)} →
        (target : ℕ) → Plan S (Reply S q) →
        ((r : Reply S q) → Responds site (k r)) → Responds site (ask q k)

cannot-abort : ∀ {site} {b : B} → ¬ Responds {S = S} {R = R} site (done (stop b))
cannot-abort ()

tail-only : {r : R} {k : B → Tree S B} →
            Responds unwinding (done (resume r k)) → (v : B) → k v ≡ done v
tail-only (tail r) v = refl

provider : ∀ {site} {arm : Tree S (Decision S R B)} → Responds site arm → Plan S R
provider (outside r k) = supply r
provider (tail r) = supply r
provider (pre q id p k) = consult id q p λ x → provider (k x)

-- Local obligations are attached to actual sources. Unused operations,
-- for example the abort operation that caused exit, require no provider.
data Protected {i} {S : Signature} {A : Set i} (ρ : Routes S) : Tree S A → Set i where
  pure : (a : A) → Protected ρ (done a)
  request-ok : (q : Command S) {k : Reply S q → Tree S A} →
               Plan S (Reply S q) → ((r : Reply S q) → Protected ρ (k r)) →
               Protected ρ (ask q k)

plan : ∀ {ρ : Routes S} {t : Tree S A} → Protected ρ t → Plan S A
plan (pure a) = supply a
plan {ρ = ρ} (request-ok q reply k) = consult (ρ q) q reply λ r → plan (k r)

original-route : {ρ : Routes S} {q : Command S} {k : Reply S q → Tree S A}
                 (reply : Plan S (Reply S q)) (safe : ∀ r → Protected ρ (k r)) →
                 events (plan (request-ok q reply safe)) ≡
                 (ρ q , q) ∷ (events reply ++ events (plan (safe (deliver reply))))
original-route reply safe = refl

record Job (S : Signature) : Set where
  constructor deferred
  field
    ticket : ℕ
    captured : Routes S
    action : Tree S ⊤
    safe : Protected captured action

open Job public

data Exit (A : Set i) : Set i where
  normal : A → Exit A
  discarded : Exit A

module Closing (S : Signature) where
  open Effects.Ownership (Job S) public

  -- Preserve each job boundary, even for an action that issues no requests.
  perform : Job S → ℕ × List (Address S)
  perform j = ticket j , events (plan (safe j))

  log : Stack → List (ℕ × List (Address S))
  log s = map perform (order s)

  original-jobs : ∀ {s xs} → Drain s xs → map perform xs ≡ log s
  original-jobs d = cong (map perform) (exact d)

  close : Stack → Exit A → (A → B) → List (ℕ × List (Address S)) × Exit B
  close s (normal a) f = log s , normal (f a)
  close s discarded f = log s , discarded

  no-result : (s : Stack) (f : A → B) → close s discarded f ≡ (log s , discarded)
  no-result s f = refl

  -- Even with an uninhabited normal result type, the stack can unwind.
  empty-result : (s : Stack) → Exit ⊥
  empty-result s = snd (close s discarded (id {A = ⊥}))

  top-first : (j : Job S) (s : Stack) → log (j ▷ s) ≡ perform j ∷ log s
  top-first j s = refl

-- A contract is indexed by both the command and the actual destination.
-- Below, a plan for a different same-named provider cannot discharge it.
Contract : Signature → Set₁
Contract S = ℕ → (q : Command S) → Plan S (Reply S q) → Set

data Authorized {i} {S : Signature} {A : Set i} (Γ : Contract S) : Plan S A → Set i where
  value : (v : A) → Authorized Γ (supply v)
  service : ∀ {id q p} {k : Reply S q → Plan S A} →
            Γ id q p → Authorized Γ p → (∀ r → Authorized Γ (k r)) →
            Authorized Γ (consult id q p k)

at-source : ∀ {Γ : Contract S} {ρ : Routes S} {q : Command S}
            {k : Reply S q → Tree S A} (p : Plan S (Reply S q))
            (next : ∀ r → Protected ρ (k r)) →
            Authorized Γ (plan (request-ok q p next)) → Γ (ρ q) q p
at-source p next (service auth _ _) = auth

-- When two routes have the same command, an authorization for the
-- local provider still cannot be used by a tunneled request.
module Collision where
  trace : Signature
  trace = signature ℕ (λ _ → ⊤)

  allowed : Contract trace
  allowed destination _ _ = destination ≡ 1

  mark : (destination n : ℕ) →
         Protected (λ _ → destination) (request trace n)
  mark destination n = request-ok n (supply tt) pure

  local : (n : ℕ) → Authorized allowed (plan (mark 1 n))
  local n = service refl (value tt) value

  tunneled : (n : ℕ) → ¬ Authorized allowed (plan (mark 2 n))
  tunneled n (service () _ _)

  open Closing trace

  job : (id destination : ℕ) → Job trace
  job id dest = deferred id (λ _ → dest) (request trace id) (mark dest id)

  body : Stack
  body = job 3 2 ▷ job 1 1 ▷ end

  arm : Stack
  arm = job 2 2 ▷ end

  transfer-before-abort : Move (arm ∙ held body end) (body ∙ arm ∙ end)
  transfer-before-abort = resume {arm = arm} {p = body} {s = end}

  resumed : log (body ∙ arm ∙ end) ≡
            (3 , (2 , 3) ∷ []) ∷ (1 , (1 , 1) ∷ []) ∷ (2 , (2 , 2) ∷ []) ∷ []
  resumed = refl

  unresumed : log (arm ∙ held body end) ≡
              (2 , (2 , 2) ∷ []) ∷ (3 , (2 , 3) ∷ []) ∷ (1 , (1 , 1) ∷ []) ∷ []
  unresumed = refl
