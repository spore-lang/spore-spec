{-# OPTIONS --safe --without-K #-}

-- What a successful run of a recursive declaration exposes. The
-- compiler supplies a tree of static sites. Each invocation below
-- records a selected site, its caller and exactly its local values.
open import Foundation
open import Inference.Program.Operands as O using (Change)
open import Data.Dickson using (Fin)
open import Inference.Program.Syntax using (module Language)
import Inference.Program.Replay as R
import Inference.Program.Returns as Returns
import Inference.Program.Branch as B
import Inference.Program.BranchCheck as Check
import Inference.Program.BranchSharing as Sharing

module Inference.Program.CallTrace {m : ℕ} (D : Language.Program (Fin m)) (problem : R.Query m)
    (plan : Returns.Shape (Fin m) (R.Query.witness problem)) where

open Language (Fin m)
open R.Query problem using (types; left-end; witness)
open Returns (Fin m) using (Label; labels; emit; recur; block)
open import Inference.Program.Machine D using (Runs; run; complete; unique)
open import Inference.Program.Telescope D using (Evaluated; done′; given)
import Inference.Program.SourcePath D as Path
import Inference.Program.Substitution D as S

record Entry : Set where
  constructor at-call
  field
    source : Label
    caller locals : Env

private
  variable
    v : Value
    rhs : Term
    a : Label
    γ ξ δ : Env
    ts : List Term
    c : Change
    es : List Entry

-- The same v must work for the declaration and the actual operand
-- at every invocation. Selection must reach the recorded environment.
record Visit (rhs : Term) (v : Value) (a : Label) (γ ξ : Env) : Set where
  constructor visit
  field
    written : At a (labels [] plan)
    left : Runs (run left-end γ) v
    right : Runs (run rhs γ) v
    arrived : Path.Reaches (Path.body-at [] plan γ) a ξ
    operand : Runs (run (snd (snd a)) ξ) v

  whole : Runs (run witness γ) v
  whole k h = Path.enters arrived k (operand k h)

-- In particular, there is no step for an unread position. To
-- continue, the arguments written at this position have to produce
-- the environment of the next entry, in declaration order.
data Chain (rhs : Term) : Value → Env → List Entry → Set where
  finish : Visit rhs v a γ ξ → fst (snd a) ≡ emit →
    Chain rhs v γ (at-call a γ ξ ∷ [])
  advance : ∀ {w} → Visit rhs v a γ ξ → fst (snd a) ≡ recur ts c →
    Evaluated ξ types ts δ → O.project (O.pull c) v w ≡ v → Chain rhs w δ es →
    Chain rhs v γ (at-call a γ ξ ∷ es)

record Descent (K : Value → Env → Set) (v : Value) (ξ : Env) (ts : List Term) (c : Change) : Set where
  constructor down
  field
    actuals : Env
    index : Value
    evaluated : Evaluated ξ types ts actuals
    agrees : O.project (O.pull c) v index ≡ v
    subtree : K index actuals

-- An independent call has a child at its own occurrence, even
-- when two siblings share a site, arguments or an equal answer.
-- Inspecting the parent uses this tree lazily: both rows are
-- certified, only the reached requests contribute to the log.
data Tree (s : O.Signature) (mode : B.Mode) (rhs : Term) : Value → Env → Set where
  node : ∀ {path b t} → Visit rhs v (path , block b , t) γ ξ →
    Check.Checked s mode (Check.initial s mode) b × Sharing.Paths.Linked mode b →
    (∀ {ts c} → B.Site ts c b → Descent (Tree s mode rhs) v ξ ts c) →
    Tree s mode rhs v γ

endpoint : ∀ {s mode} → Tree s mode rhs v γ → Runs (run left-end γ) v
endpoint (node p _ _) = Visit.left p

index-unique : ∀ {s mode rhs′ w} → Tree s mode rhs v γ → Tree s mode rhs′ w γ → v ≡ w
index-unique h k = unique (complete (endpoint h)) (complete (endpoint k))

same-arguments : ∀ {as ρ} → Evaluated ξ as ts ρ → Evaluated ξ as ts δ → ρ ≡ δ
same-arguments done′ done′ = refl
same-arguments (given p ps) (given q qs) =
  cong₂ _∷_ (unique (complete p) (complete q)) (same-arguments ps qs)

-- Agreement is on all the calls and captures. No hypothesis about
-- equality of the final answers or choice of right endpoint is needed.
determined : ∀ {rhs′ w fs} → Chain rhs v γ es → Chain rhs′ w γ fs → es ≡ fs
determined (finish p _) (finish q _) with Path.determined (Visit.arrived p) (Visit.arrived q)
... | refl , refl = refl
determined (finish p h) (advance q k _ _ _) with Path.determined (Visit.arrived p) (Visit.arrived q)
... | refl , refl with trans (sym h) k
...   | ()
determined (advance p h _ _ _) (finish q k) with Path.determined (Visit.arrived p) (Visit.arrived q)
... | refl , refl with trans (sym h) k
...   | ()
determined (advance p h xs _ ps) (advance q k ys _ qs) with Path.determined (Visit.arrived p) (Visit.arrived q)
... | refl , refl with trans (sym h) k
...   | refl with same-arguments xs ys
...     | refl = cong (_ ∷_) (determined ps qs)

module Later (σ : ℕ → Value) where
  open S σ
  change : Entry → Entry
  change (at-call a γ ξ) = at-call a (env γ) (env ξ)

  arguments : ∀ {as} → Evaluated ξ as ts δ → Evaluated (env ξ) as ts (env δ)
  arguments done′ = done′
  arguments (given p ps) = given (replay (complete p)) (arguments ps)

  private
    again : Visit rhs v a γ ξ → Visit rhs (val v) a (env γ) (env ξ)
    again (visit w l r e u) = visit w (replay (complete l)) (replay (complete r))
      (Path.Later.replay-path σ e) (replay (complete u))

  replay-tree : ∀ {s mode} → Tree s mode rhs v γ → Tree s mode rhs (val v) (env γ)
  replay-tree (node p h children) = node (again p) h λ {ts} {c} i →
    let down δ w xs eq t = children i
    in down (env δ) (val w) (arguments xs) (O.mapped val (O.pull c) eq) (replay-tree t)

  replay-all : Chain rhs v γ es → Chain rhs (val v) (env γ) (map change es)
  replay-all (finish p h) = finish (again p) h
  replay-all (advance {c = c} p h xs eq tail) =
    advance (again p) h (arguments xs) (O.mapped val (O.pull c) eq) (replay-all tail)

  same-calls : ∀ {rhs′ w fs} → Chain rhs v γ es → Chain rhs′ w (env γ) fs → fs ≡ map change es
  same-calls h q = determined q (replay-all h)

  private
    unchanged : ∀ steps → map Entry.source (map change steps) ≡ map Entry.source steps
    unchanged [] = refl
    unchanged (e ∷ es) = cong (Entry.source e ∷_) (unchanged es)

  same-sites : ∀ {rhs′ w fs} → Chain rhs v γ es → Chain rhs′ w (env γ) fs →
    map Entry.source fs ≡ map Entry.source es
  same-sites {es = es} h q = trans (cong (map Entry.source) (same-calls h q)) (unchanged es)
