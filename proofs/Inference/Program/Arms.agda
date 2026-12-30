{-# OPTIONS --safe --without-K #-}

-- All arms must typecheck. Merely running an ordered match, even on
-- every input, cannot detect a bad refl in a shadowed arm. Expose
-- each arm in front of its siblings, retaining its own guards, its
-- telescope and the original fallback. This is a sufficient check
-- covering literal exclusions and independent constructor fields.
open import Foundation
open import Data.Dickson using (Fin)
open import Inference.Program.Syntax
open import Inference.Program.Flow using (Table)
import Inference.Program.Replay as R

module Inference.Program.Arms {m : ℕ} (D : Language.Program (Fin m))
    (direct : Table m) (q : R.Query m) where

open Language (Fin m)
open R.Query q hiding (ρ)
open import Inference.Program.Machine D
open import Inference.Program.Rank D using (Envs; base)
open import Evidence.Decision using (Witness; extract)
import Evidence.Matrix as M
import Data.Decision as C
import Inference.Program.Substitution D as S
import Inference.Program.Family D direct as F
open import Inference.Program.Literals D using (layers)

bound : ℕ
bound = layers left-end right-end witness

import Inference.Program.Opening D direct q as O
module Local = O.Review

private
  variable
    x t u b : Term
    p r : Pattern
    gs hs : Tests
    bs : Rows
    d : ℕ
    ρ ξ η : Env

-- A catch-all can use failed unguarded literal tests. Binding the
-- residual value changes its telescope, but not those exclusions.
private
  catch-all : Pattern → Bool
  catch-all wild = true
  catch-all bind = true
  catch-all _ = false

  Candidate = Bool × Rows

  protect : Pattern → Tests → Term → Candidate → Candidate
  protect (number i) done t (true , bs) = true , arm (number i) done t bs
  protect (test c) done t (true , bs) = true , arm (test c) done t bs
  protect _ _ _ a = a

  select-body : Rows → Pattern → Tests → Term → Candidate
  select-body bs p gs u = catch-all p , arm p gs u bs

  expose : Term → Candidate → Term
  expose x a = match x (snd a)

-- A path records precisely which row to expose at each nested match.
-- No choice can introduce a new guard, scrutinee or body.
mutual
  data Focus : Term → Term → Set where
    original : Focus t t
    local : Focus t u → Focus (let-in x t) (let-in x u)
    nested : ∀ {c} → Pick bs bs c → Focus (match x bs) (expose x c)

  data Pick (all : Rows) : Rows → Candidate → Set where
    this : Focus t u → Pick all (arm p gs t bs) (select-body all p gs u)
    later : ∀ {c} → Pick all bs c → Pick all (arm r hs b bs) (protect r hs b c)

private
  mutual
    variants : Term → List Term
    variants t = t ∷ children t

    children : Term → List Term
    children (let-in x t) = map (let-in x) (children t)
    children (match x bs) = map (expose x) (arms bs bs)
    children _ = []

    arms : Rows → Rows → List Candidate
    arms all end = []
    arms all (arm p gs t bs) =
      map (select-body all p gs) (variants t) ++ map (protect p gs t) (arms all bs)

  mutual
    member : Focus t u → At u (variants t)
    member original = here
    member (local {x = x} h) with member h
    ... | here = here
    ... | there k = there (M.mapped (let-in x) k)
    member (nested {x = x} h) = there (M.mapped (expose x) (picked h))

    picked : ∀ {all c} → Pick all bs c → At c (arms all bs)
    picked (this h) = M.prefix (M.mapped (select-body _ _ _) (member h))
    picked (later {r = r} {hs = hs} {b = b} h) =
      M.suffix (map (select-body _ r hs) (variants b)) (M.mapped (protect r hs b) (picked h))

goal : Term → R.Query m
goal u = R.query types carrier left-end right-end u

Proof : ℕ → Set
Proof d = ∀ {u} → Focus witness u → F.Proof (goal u) d

private
  _>>=_ = then-match

  all : ∀ d fuel ts → Choice (C.All (λ u → F.Proof (goal u) d) ts)
  all d fuel [] = hit λ ()
  all d fuel (t ∷ ts) = do
    h ← F.search (goal t) d fuel
    k ← all d fuel ts
    hit λ { here → h ; (there p) → k p }

search : ∀ d → ℕ → Choice (Proof d)
search d fuel = do
  h ← all d fuel (variants witness)
  hit λ p → h (member p)

verify : ∀ d fuel → Witness (search d fuel) → Proof d
verify d fuel = extract (search d fuel)

-- Pointwise validity of every exposed arm and conversion in each
-- original lexical scope are distinct obligations of a source proof.
record Checked (d : ℕ) : Set where
  constructor checked
  field
    symbolic : Proof d
    allowance : ℕ
    opened : Witness (Local.source allowance)
  module Sites = Local.Sites allowance opened
  field
    local-proof : Sites.Proof

  local-related = Sites.related
  local-conversions = Sites.converted local-proof
  local-commutes = Sites.later local-proof

module Sound (proof : Proof d) where
  module Ordered = F.Sound (goal witness) (proof original)
  open Ordered public using (all-inputs; related; head-result; pointwise)

  -- A successful pattern/guard prefix enters b with bindings η. All
  -- three runs return the same value, including after an arbitrary
  -- further simultaneous substitution of data for free slots.
  branch-body : Focus witness u → Envs base Γ ρ ξ → (run u ρ ▷ []) ↝ (run b η ▷ []) →
    ∀ σ → Σ Value λ v →
      (S.act σ (run left-end ρ ▷ []) ↝ (return v ▷ [])) ×
      (S.act σ (run right-end ρ ▷ []) ↝ (return v ▷ [])) ×
      (S.act σ (run b η ▷ []) ↝ (return v ▷ []))
  branch-body {u = u} h e prefix σ with F.Sound.all-inputs (goal u) (proof h) e
  ... | v , l , r , z = S.val σ v , S.steps σ l , S.steps σ r , S.steps σ (suffix prefix z)

-- Refuting the exposed arm refutes the static obligation, even if
-- the bad arm could never be selected by the ordered evaluator.
module Branch {u : Term} (h : Focus witness u) where
  open F (goal u) public using (module Sample; Valid; find; module Counterexample)

  refute : ¬ Valid → ∀ {d} → ¬ Proof d
  refute bad p = bad (F.valid (goal u) (p h))
