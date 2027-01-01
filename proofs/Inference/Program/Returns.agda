{-# OPTIONS --safe --without-K #-}

-- The index of k or refl is itself a complete expression. A match
-- inside k(t) has one source application. A match whose two bodies
-- apply k has two. A recursive call also carries the context that
-- consumes its result, even when the leading index stays the same.
module Inference.Program.Returns (Name : Set) where

open import Foundation
open import Evidence.Decision using (Witness; extract)
import Inference.Program.Operands as O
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

module Suffix (s : O.Signature) (plan : Shape t) where
  private
    operands : Label → O.Change
    operands p = change (fst (snd p))

  -- Compare with the applications synthesized at pre-expect sites.
  -- Each family receives its actual prefix. Only a successful check
  -- of the complete substitution permits recording the declared result.
  private
    entries : O.Families → List O.Expr → List O.Expr → List (ℕ × List O.Expr)
    entries m ps [] = []
    entries m ps (x ∷ xs) =
      (length ps , O.Symbolic.image m (O.ambient m) (length ps) (O.inputs s (length ps) ps)) ∷ entries m (ps ++ (x ∷ [])) xs

    arguments : O.Change → List O.Expr
    arguments O.preserve = O.variables (O.count s)
    arguments (O.provide _ xs _ _) = xs

    readings : O.Change → List (ℕ × List O.Expr)
    readings c with T.Site.decide s c
    ... | hit (T.Site.valid h) = entries (O.families c) [] (arguments c) ++ T.Site.returns s h
    ... | _ = []

  report = map (readings ∘ operands) (labels [] plan)

  record Typed : Set where
    constructor typed
    field
      formed : T.Header.Formed s
      transfers : All (λ p → T.Site.Checked s (operands p)) (labels [] plan)

  -- Replay in written order. A rejection must identify the path
  -- and the first bad operand within the very same source action.
  private
    module Site = T.Site s
    Good = λ p → Site.Checked (operands p)

    data Visits (ps : List Label) : Set where
      missing : Visits ps
      ok : All Good ps → Visits ps
      stop : ∀ {p} → At p ps → ∀ i → Site.Denied (operands p) i → Visits ps

    visit : ∀ ps → Visits ps
    visit [] = ok λ ()
    visit (p ∷ ps) with T.Site.decide s (operands p)
    ... | miss = missing
    ... | hit (Site.denied i h) = stop here i h
    ... | hit (Site.valid g) with visit ps
    ...   | missing = missing
    ...   | stop loc i h = stop (there loc) i h
    ...   | ok gs = ok (prepend g gs)

    checked = visit (labels [] plan)

  inspect : Choice Typed
  inspect with T.Header.formation s | checked
  ... | hit h | ok gs = hit (typed h gs)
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
  ... | hit _ | ok gs | ()
  ... | hit _ | missing | ()

  refute : ∀ path i → failure ≡ hit (path , i) → ¬ Typed
  refute path i eq h =
    let p , loc , _ , bad = denial path i eq in Site.excludes i bad (Typed.transfers h loc)

  -- This log ends at the first bad type, even inside an argument
  -- of an unused let. Its contents come from the failed derivation.
  through-error : ∀ {path j args} → failure ≡ hit (path , O.post-at j args) → T.Log
  through-error {path} {j} {args} eq =
    let p , _ , _ , _ , log = denial path (O.post-at j args) eq
    in entries (O.families (operands p)) [] (arguments (operands p)) ++ log

  no-arguments : ∀ path j (eq : failure ≡ hit (path , O.family-at j)) →
    let p = fst (denial path (O.family-at j) eq) in
    ∀ xs bs → ¬ Site.Checked (O.supply (O.families (operands p)) xs bs)
  no-arguments path j eq xs bs (Site.changed g _ _ _ _) = snd (snd (snd (denial path (O.family-at j) eq))) g
