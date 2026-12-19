{-# OPTIONS --safe --without-K #-}

module Task.Ticket where

open import Foundation
open import Task.Tree using (Signature; signature; Command; Reply)

-- Countermodel for the former driver-minted ticket. These public numeric
-- fields cannot establish freshness. Task.Submission models the new issuer.
record Ticket (S : Signature) : Set where
  constructor ticket
  field
    number : ℕ
    request : Command S
open Ticket public

record Completed (S : Signature) : Set where
  constructor response
  field
    issued : Ticket S
    reply : Reply S (request issued)
open Completed public

private
  variable
    S : Signature

-- There are two obligations. Submission preserves the node's index.
-- Completion must identify a ticket with that same request.
record Matches {S : Signature} (q : Command S) (t : Ticket S) (c : Completed S) : Set where
  constructor match
  field
    submitted : request t ≡ q
    same-id : number (issued c) ≡ number t
    same-request : request (issued c) ≡ request t

deliver : {q : Command S} {t : Ticket S} (c : Completed S) →
          Matches q t c → Reply S q
deliver {S} c (match sent _ received) =
  subst (Reply S) (trans received sent) (reply c)

original : (t : Ticket S) (r : Reply S (request t)) →
           deliver {t = t} (response t r) (match refl refl refl) ≡ r
original t r = refl

-- A completion can be well typed in isolation while its reply cannot
-- inhabit the required fibre. No comparison of id alone can repair that.
ByNumber : Set₁
ByNumber = (S : Signature) (t : Ticket S) (c : Completed S) →
           number (issued c) ≡ number t → Reply S (request t)

family : Bool → Set
family true = ⊥
family false = ⊤

example : Signature
example = signature Bool family

waiting : Ticket example
waiting = ticket 7 true

other : Completed example
other = response (ticket 7 false) tt

not-by-number : ¬ ByNumber
not-by-number route = route example waiting other refl

not-a-match : ¬ Matches true waiting other
not-a-match = deliver {t = waiting} other

-- Even index equality does not prove freshness. Two submissions can
-- have exactly the same public ticket but different abstract origins.
-- Origins are ghost indices in this argument, not proposed API fields.
record Submission (S : Signature) : Set where
  constructor issue
  field
    origin : ℕ
    visible : Ticket S
open Submission public

no-origin-from-ticket :
  ¬ ((a b : Submission example) → visible a ≡ visible b → origin a ≡ origin b)
no-origin-from-ticket recover with recover (issue 0 waiting) (issue 1 waiting) refl
... | ()

-- A proof-carrying live table would suffice, as would a trusted host
-- establishing these premises. This theorem chooses neither mechanism.
module Live (S : Signature) (pool : ℕ → Ticket S) where
  Corresponds : Completed S → Set
  Corresponds c = issued c ≡ pool (number (issued c))

  dispatch : (c : Completed S) → Corresponds c →
             Reply S (request (pool (number (issued c))))
  dispatch c belongs = subst (λ t → Reply S (request t)) belongs (reply c)

  -- A consumed submission cannot be consumed again. The state is
  -- specific to an origin, even if a driver later recycles a numeric id.
  data Phase : Set where live consumed : Phase
  data Receive (t : Ticket S) (c : Completed S) : Phase → Phase → Set where
    receive : issued c ≡ t → Receive t c live consumed

  once : ∀ {t c d a b e} → Receive t c a b → ¬ Receive t d b e
  once (receive _) ()
