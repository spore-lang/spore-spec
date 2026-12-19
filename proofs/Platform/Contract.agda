{-# OPTIONS --safe --without-K #-}

module Platform.Contract where

open import Foundation
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Int using (Int)
open import Task.Tree using (Signature; signature; Tree; ∅; done; ask; run; run-pure)
open import Task.Resumption using (Handler)
open import Platform.Bytes using (Buffer)
open import Platform.Resources using (Handle; HandleResult)

-- Names denote resolved identities. A source includes its selected version.
-- Two packages may use the same module name without sharing an identity.
record Origin : Set where
  constructor origin
  field
    source target private-module : ℕ

data Client : Set where
  application ordinary : Client
  dedicated : Origin → Bool → Client
  internal : Origin → Client

data Visibility : Set where
  public-module host-module : Visibility

data Import (owner : Origin) : Client → Visibility → Set where
  exposed : Import owner application public-module
  accepted : Import owner (dedicated owner true) public-module
  local : ∀ {v} → Import owner (internal owner) v

private-binding : ∀ {o c} → Import o c host-module → c ≡ internal o
private-binding local = refl

no-transitive-grant : ∀ {o v} → ¬ Import o ordinary v
no-transitive-grant ()

same-owner : ∀ {o p ok v} → Import o (dedicated p ok) v → (p ≡ o) × (ok ≡ true)
same-owner accepted = refl , refl

one-platform : ∀ {o p q ok v w} →
               Import o (dedicated q ok) v → Import p (dedicated q ok) w → o ≡ p
one-platform x y = trans (sym (fst (same-owner x))) (fst (same-owner y))

-- The finite external data fragment. No function or reference crosses
-- this boundary. The application type below is independent of this code.
data Code : Set where
  unit boolean integer string strings bytes resource : Code

Value : Code → Set
Value unit = ⊤
Value boolean = Bool
Value integer = Int
Value string = String
Value strings = List String
Value bytes = Buffer
Value resource = Handle

-- The checked result form is available only in the return position.
data Result : Set where
  plain access : Code → Result

Output : Result → Set
Output (plain a) = Value a
Output (access a) = HandleResult (Value a)

-- Distinct byte, text and handle codes prevent a linker from silently
-- substituting a string decoder or an integer resource descriptor.
raw-not-text : ¬ (bytes ≡ string)
raw-not-text ()

handle-not-number : ¬ (resource ≡ integer)
handle-not-number ()

Inputs : List Code → Set
Inputs [] = ⊤
Inputs (a ∷ as) = Value a × Inputs as

record Port : Set where
  constructor port
  field
    name : ℕ
    arguments : List Code
    result : Result
    runtime : Bool
open Port public

data Unique : List Port → Set where
  empty : Unique []
  fresh : ∀ {p ps} → ¬ At (name p) (map name ps) → Unique ps → Unique (p ∷ ps)

-- Same names, arrows and types in either direction. Order is irrelevant.
record Exact (required supplied : List Port) : Set where
  constructor exact
  field
    unique-required : Unique required
    unique-supplied : Unique supplied
    provide : ∀ {p} → At p required → At p supplied
    declared : ∀ {p} → At p supplied → At p required
open Exact public

record Interface : Set where
  constructor interface
  field
    owner : Origin
    operations exports : List Port
open Interface public

record Link (spec implementation : Interface) : Set where
  constructor link
  field
    selected : owner spec ≡ owner implementation
    native : Exact (operations spec) (operations implementation)
    entries : Exact (exports spec) (exports implementation)
    effectful : ∀ {p} → At p (operations spec) → runtime p ≡ true
    supports-stale : ∀ {p} → At p (operations spec) → At resource (arguments p) →
                     Σ Code (λ a → result p ≡ access a)
open Link public

reject-origin : ∀ {s h} → ¬ (owner s ≡ owner h) → ¬ Link s h
reject-origin neq l = neq (selected l)

reject-missing : ∀ {s h p} → At p (operations s) → ¬ At p (operations h) → ¬ Link s h
reject-missing slot missing l = missing (provide (native l) slot)

reject-extra : ∀ {s h p} → At p (operations h) → ¬ At p (operations s) → ¬ Link s h
reject-extra slot extra l = extra (declared (native l) slot)

reject-pure : ∀ {s h p} → At p (operations h) → runtime p ≡ false → ¬ Link s h
reject-pure slot eq l with trans (sym (effectful l (declared (native l) slot))) eq
... | ()

reject-unchecked : ∀ {s h p a} → At p (operations h) → At resource (arguments p) →
                   result p ≡ plain a → ¬ Link s h
reject-unchecked slot input raw l with supports-stale l (declared (native l) slot) input
... | code , checked with trans (sym checked) raw
...   | ()

reject-duplicate : ∀ {p q ps} → name p ≡ name q → ¬ Unique (p ∷ q ∷ ps)
reject-duplicate {q = q} {ps} eq (fresh absent rest) =
  absent (subst (λ n → At n (name q ∷ map name ps)) (sym eq) here)

-- The host can only be called through an actual position of this table.
-- The command also determines the reply type, including after relinking.
record Call (table : List Port) : Set where
  constructor call
  field
    operation : Port
    position : At operation table
    inputs : Inputs (arguments operation)
open Call public

Response : ∀ {table} → Call table → Set
Response c = Output (result (operation c))

protocol : List Port → Signature
protocol table = signature (Call table) Response

forward : ∀ {xs ys} → Exact xs ys → Call xs → Call ys
forward e (call p slot args) = call p (provide e slot) args

backward : ∀ {xs ys} → Exact xs ys → Call ys → Call xs
backward e (call p slot args) = call p (declared e slot) args

reply-preserved : ∀ {xs ys} (e : Exact xs ys) (c : Call xs) →
                  Response (forward e c) ≡ Response c
reply-preserved e c = refl

bind-host : ∀ {s h State} → Link s h → Handler (protocol (operations h)) State →
            Handler (protocol (operations s)) State
bind-host l host c = host (forward (native l) c)

effects : Interface → Bool → Signature
effects spec true = protocol (operations spec)
effects spec false = ∅

Exports : Interface → Set
Exports s = (c : Call (exports s)) → Tree (effects s (runtime (operation c))) (Response c)

-- A connection is checked in the empty effect signature. Its *result*
-- can contain callbacks, including ones that request runtime operations.
Adapter : Interface → Set → Set
Adapter s App = App → Tree ∅ (Exports s)

connect : ∀ {s App} → Adapter s App → App → Exports s
connect adapter app = run (adapter app)

silent : ∀ {s App} (adapter : Adapter s App) (app : App) →
         done (connect adapter app) ≡ adapter app
silent adapter app = run-pure (adapter app)

-- The host selects an export from its *own* table. A checked link
-- transports this call back to the corresponding Spore callback.
invoke : ∀ {s h} → Link s h → Exports s → (c : Call (exports h)) →
         Tree (effects s (runtime (operation c))) (Response c)
invoke l callbacks c = callbacks (backward (entries l) c)

-- With no available operations the connection cannot manufacture a value
-- of an empty type. It also cannot inspect the instance's host state.
no-answer : ¬ Tree ∅ ⊥
no-answer = run
