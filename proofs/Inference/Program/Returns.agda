{-# OPTIONS --safe --without-K #-}

-- The index of k or refl is itself a complete expression. A match
-- inside k(t) has one source application. A match whose two bodies
-- apply k has two. A recursive call also carries the context that
-- consumes its result, even when the leading index stays the same.
module Inference.Program.Returns (Name : Set) where

open import Foundation
open import Evidence.Decision using (Witness; extract)
import Inference.Program.Operands as O
import Inference.Program.Branch as B
import Inference.Program.BranchCheck as Check
import Inference.Program.Transfers as T
open import Data.Decision using (All; prepend)
open import Inference.Program.Syntax
open Language Name

private
  variable
    p : Pattern
    gs : Tests
    bs : Rows
    x t : Term

data Action : Set where
  emit : Action
  block : B.Code Term → Action
  recur : List Term → O.Change → Action
  -- The checker stopped before it elaborated this call. Its position
  -- is known, but it cannot justify a transfer or a completed run.
  unread : O.Change → Action

mutual
  data Shape : Term → Set where
    terminal : Action → Shape t
    binding : Shape t → Shape (let-in x t)
    split : Branches bs → Shape (match x bs)

  data Branches : Rows → Set where
    end′ : Branches end
    row : Shape t → Branches bs → Branches (arm p gs t bs)

pattern site = terminal emit
pattern returning b = terminal (block b)
pattern again ts = terminal (recur ts O.preserve)
pattern passing ts xs fs = terminal (recur ts (O.supply O.retain xs fs))
pattern reindex ts a rows xs fs = terminal (recur ts (O.supply (O.redirect a rows) xs fs))
pattern followed ts m xs fs us t = terminal (recur ts (O.provide m xs fs (O.resume us t)))
pattern inside ts m xs fs us t = terminal (recur ts (O.provide m xs fs (O.inline us t)))
pattern deferred = terminal (unread O.preserve)
pattern preparing a rows xs fs = terminal (unread (O.supply (O.redirect a rows) xs fs))

-- A direct query may use all of its tail positions. Source replay
-- instead provides a shape checked against the very same resolved term.
mutual
  all : ∀ t → Shape t
  all (let-in x t) = binding (all t)
  all (match x bs) = split (rows bs)
  all _ = site

  rows : ∀ bs → Branches bs
  rows end = end′
  rows (arm _ _ t bs) = row (all t) (rows bs)

Label = List ℕ × Action × Term

mutual
  labels : List ℕ → Shape t → List Label
  labels {t} path (terminal action) = (path , action , t) ∷ []
  labels path (binding s) = labels path s
  labels path (split ss) = indices path 0 ss

  indices : List ℕ → ℕ → Branches bs → List Label
  indices path i end′ = []
  indices path i (row s ss) = labels (path ++ (i ∷ [])) s ++ indices path (suc i) ss

-- Keep the suffix on the action itself. Two branches with the same
-- data index can still have different field or callback substitutions.
change : Action → O.Change
change (recur _ c) = c
change (unread c) = c
change emit = O.preserve
change (block _) = O.preserve

module Suffix (s : O.Signature) (plan : Shape t) where
  private
    operands : Label → O.Change
    operands p = change (fst (snd p))

  -- Compare with the applications synthesized at pre-expect sites.
  -- Each family receives its actual prefix. Only a successful check
  -- of the complete substitution permits recording the declared result.
  private
    readings : O.Change → List (ℕ × List O.Expr)
    readings c with T.Site.decide s c
    ... | hit (T.Site.valid h) = T.Site.fields s c ++ T.Site.returns s h
    ... | _ = []

  report = map (readings ∘ operands) (labels [] plan)

  private
    single : Action → Set
    single (block _) = ⊥
    single _ = ⊤

  record Typed : Set where
    constructor typed
    field
      formed : T.Header.Formed s
      simple : All (λ p → single (fst (snd p))) (labels [] plan)
      transfers : All (λ p → T.Site.Checked s (operands p)) (labels [] plan)

  -- Replay in written order. A rejection must identify the path
  -- and the first bad operand within the very same source action.
  private
    module Site = T.Site s
    Good = λ p → Site.Checked (operands p)

    data Visits (ps : List Label) : Set where
      missing : Visits ps
      ok : All (λ p → single (fst (snd p))) ps → All Good ps → Visits ps
      stop : ∀ {p} → At p ps → ∀ i → Site.Denied (operands p) i → Visits ps

    visit : ∀ ps → Visits ps
    simple? : ∀ a → Choice (single a)
    simple? (block _) = miss
    simple? (recur _ _) = hit tt
    simple? (unread _) = hit tt
    simple? emit = hit tt

    visit [] = ok (λ ()) (λ ())
    visit (p ∷ ps) with simple? (fst (snd p))
    ... | miss = missing
    ... | hit one′ with T.Site.decide s (operands p)
    ... | miss = missing
    ... | hit (Site.denied i h) = stop here i h
    ... | hit (Site.valid g) with visit ps
    ...   | missing = missing
    ...   | stop loc i h = stop (there loc) i h
    ...   | ok ss gs = ok (prepend one′ ss) (prepend g gs)

    checked = visit (labels [] plan)

  inspect : Choice Typed
  inspect with T.Header.formation s | checked
  ... | hit h | ok ss gs = hit (typed h ss gs)
  ... | _ | _ = miss

  verify : Witness inspect → Typed
  verify = extract inspect

  failure : Choice (List ℕ × O.Position)
  failure with T.Header.formation s | checked
  ... | hit _ | stop {p} _ i _ = hit (fst p , i)
  ... | _ | _ = miss

  denial : ∀ path i → failure ≡ hit (path , i) →
    Σ Label λ p → At p (labels [] plan) × (fst p ≡ path) × Site.Denied (operands p) i
  denial path i eq with T.Header.formation s | checked | eq
  ... | miss | _ | ()
  ... | hit _ | stop {p} loc _ bad | refl = p , loc , refl , bad
  ... | hit _ | ok _ gs | ()
  ... | hit _ | missing | ()

  refute : ∀ path i → failure ≡ hit (path , i) → ¬ Typed
  refute path i eq h =
    let p , loc , _ , bad = denial path i eq in Site.excludes i bad (Typed.transfers h loc)

  -- This log ends at the first bad type, even inside an argument
  -- of an unused let. Its contents come from the failed derivation.
  through-error : ∀ {path j args} → failure ≡ hit (path , O.post-at j args) → T.Log
  through-error {path} {j} {args} eq =
    let p , _ , _ , _ , log = denial path (O.post-at j args) eq
    in Site.fields (operands p) ++ log

  no-arguments : ∀ path j (eq : failure ≡ hit (path , O.family-at j)) →
    let p = fst (denial path (O.family-at j) eq) in
    ∀ xs bs → ¬ Site.Checked (O.supply (O.families (operands p)) xs bs)
  no-arguments path j eq xs bs h = snd (snd (snd (denial path (O.family-at j) eq)))
    (Site.family-ok (fst h))

-- All rows share one decidable source judgment. The successful
-- derivations consumed by Iteration are exactly those whose synthesis
-- log is compared to the live checker. On rejection the log stops at
-- the innermost failing argument, even in a never selected row.
module Blocks (s : O.Signature) (mode : B.Mode) (plan : Shape t) where
  private
    module C = Check s mode

  Good : Action → Set
  Good (block b) = C.Checked C.initial b
  Good _ = ⊥

  AtLabel : Label → Set
  AtLabel x = Good (fst (snd x))

  Typed = T.Header.Formed s × All AtLabel (labels [] plan)
  Fault = List ℕ × C.Fault

  private
    data Scan (ps : List Label) : Set where
      complete : List T.Log → All AtLabel ps → Scan ps
      stopped : Fault → List T.Log → ¬ All AtLabel ps → Scan ps
      missing : Scan ps

    scan : ∀ ps → Scan ps
    scan [] = complete [] λ ()
    scan ((path , block b , _) ∷ ps) with C.read [] C.initial b
    ... | C.unavailable = missing
    ... | C.rejected fault log no′ = stopped (path , fault) (log ∷ []) λ h → no′ (h here)
    ... | C.accepted log h with scan ps
    ...   | missing = missing
    ...   | complete logs hs = complete (log ∷ logs) (prepend h hs)
    ...   | stopped fault logs no′ = stopped fault (log ∷ logs) λ hs → no′ (hs ∘ there)
    scan (_ ∷ _) = missing

    checked = scan (labels [] plan)

  inspect : Choice Typed
  inspect with T.Header.formation s | checked
  ... | hit h | complete _ hs = hit (h , hs)
  ... | _ | _ = miss

  report : List T.Log
  report with checked
  ... | complete logs _ = logs
  ... | stopped _ logs _ = logs
  ... | missing = []

  failure : Choice Fault
  failure with T.Header.formation s | checked
  ... | hit _ | stopped i _ _ = hit i
  ... | _ | _ = miss

  refute : ∀ i → failure ≡ hit i → ¬ Typed
  refute i eq with T.Header.formation s | checked | eq
  ... | miss | _ | ()
  ... | hit _ | complete _ _ | ()
  ... | hit _ | missing | ()
  ... | hit _ | stopped _ _ no′ | refl = λ h → no′ (snd h)
