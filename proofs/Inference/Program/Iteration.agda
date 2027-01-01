{-# OPTIONS --safe --without-K #-}

-- Tail calls of a dependent declaration. The ordinary program computes
-- indices. A return instruction records the actual callback or all the
-- arguments of a recursive transfer. Reentry checks the entire result
-- index at that transfer, including the effects of later substitutions.
open import Foundation
open import Data.Dickson using (Fin; first)
open import Inference.Program.Syntax
open import Inference.Program.Flow using (Table; Matrix; graph; source; module Edges)
import Inference.Program.Arms as Arms
import Inference.Program.Transparency as Visibility
import Inference.Program.Returns as Returns
import Inference.Program.Operands as O
import Inference.Program.Replay as R

module Inference.Program.Iteration {m : ℕ} (D : Language.Program (Fin m))
    (direct : Table m) (problem : R.Query m)
    (plan : Returns.Shape (Fin m) (R.Query.witness problem)) (boundary : Visibility.Access D) where

open Language (Fin m)
open import Inference.Program.Machine D using (unique; run; _▷_; _↝_; return)
open import Inference.Program.Rank D
open import Inference.Program.Telescope D using (Evaluated)
open import Inference.Program.Typing D direct using (Arguments; none′; arg′)
open import Inference.Program.Check D direct using (arguments; check-at)
import Inference.Program.Reentry D direct problem boundary as Reentry
open import Inference.Program.Patterns using (Context; Origin; free; input-at; module Scope)
open Scope {Fin m} using (origin)
open import Evidence.Decision using (Witness; extract)
open import Evidence.Matrix using (gather)
open import Data.Decision using (All)
open import Data.WellFounded using (Acc; below)
open Returns (Fin m) using (Action; emit; recur; unread)

private
  _>>=_ = then-match
  variable
    Γ : Context
    ρ ξ xs ys : Env
    ts : List Term
    as : List Ty

  free-env : Values as xs ys → Envs base (map (λ a → a , free) as) xs ys
  free-env no-values = nil′
  free-env (actual r a) = extend r tt (free-env a)

  padded : Values as xs ys → ∀ j → sizes as xs ys (length as + j) ≡ mark unit one one
  padded no-values j = refl
  padded (actual _ a) j = padded a j

  -- A rebuilt value or closure gives no size information. A copied
  -- value may come from a different slot. These columns relate
  -- padded units and cannot supply a strict descent.
  types = R.Query.types problem

  link : Choice ℕ → Origin
  link miss = free
  link (hit i) = input-at (length types + i)

  constant : ∀ refs {n : Axes} → (∀ j → n (length types + j) ≡ mark unit one one) →
    ∀ j → Holds (source (map link refs) j) n (mark unit one one)
  constant [] h j = tt
  constant (miss ∷ _) h zero = tt
  constant (hit i ∷ _) h zero = h i
  constant (_ ∷ rs) {n} h (suc j) = constant rs {n} h j

  trailing : ∀ refs {n : Axes} → (∀ j → n (length types + j) ≡ mark unit one one) →
    Arguments miss Γ ts as → Values as xs ys →
    (∀ j → Holds (source (map (origin Γ) ts) j) n (sizes as xs ys j)) →
    ∀ j → Holds (source (map (origin Γ) ts ++ map link refs) j) n (sizes as xs ys j)
  trailing rs {n} h none′ no-values k = constant rs {n} h
  trailing rs h (arg′ _ a) (actual _ r) k zero = k zero
  trailing rs {n} h (arg′ _ a) (actual _ r) k (suc j) =
    trailing rs {n} h a r (λ k′ → k (suc k′)) j

module Client = Arms.For.Client D direct problem plan boundary
open import Inference.Program.Opening D direct problem using (Leaf; module Leaf; module Dispatch)

data Convention : Set where
  dependent : O.Signature → Convention
  by-identity : Convention

with-fields : ℕ → Convention
with-fields n = dependent (O.standard n)

private
  size : Convention → ℕ
  size (dependent s) = O.width s
  size by-identity = 0

  field-slot : O.Expr → Choice ℕ
  field-slot (O.arg i) = hit i
  field-slot _ = miss

  operation-slot : ℕ → O.Body → Choice ℕ
  operation-slot n (O.ref i) = hit (n + i)
  operation-slot n (O.lambda _) = miss

  columns : Convention → O.Change → List (Choice ℕ)
  columns style O.preserve = O.prefix (size style) hit
  columns (dependent s) (O.supply _ ts bs) = map field-slot ts ++ map (operation-slot (O.count s)) bs
  columns by-identity (O.supply _ _ _) = []

  origins : Convention → O.Change → Context → List Term → List Origin
  origins style u Γ ts = map (origin Γ) ts ++ map link (columns style u)

  module Layout = Returns (Fin m)

  Suffix : Convention → Set
  Suffix (dependent s) = Layout.Suffix.Typed s plan
  Suffix by-identity = All (λ a → Layout.change (fst (snd a)) ≡ O.preserve) (Layout.labels [] plan)

  prepare : ∀ style → Choice (Suffix style)
  prepare (dependent s) = Layout.Suffix.inspect s plan
  prepare by-identity = gather (λ a → unchanged (Layout.change (fst (snd a)))) (Layout.labels [] plan)
    where
    unchanged : ∀ u → Choice (u ≡ O.preserve)
    unchanged O.preserve = hit refl
    unchanged (O.supply _ _ _) = miss

width : Convention → ℕ
width style = size style + length types

module Check (proof : Client.Checked) (style : Convention) (observed : List (Matrix (width style))) where
  open Client.Checked proof using (module Sites; delivers)
  open R.Review.Typed Sites.typed using (module Total)
  open Reentry Sites.typed
  private
    table : Table 1
    table = graph (width style) (λ _ _ → observed)
  open Calls table
  open Edges table

  data Transfer (c : Leaf) : Action → Set where
    finish : Transfer c emit
    repeat : ∀ {u} → Arguments miss (Leaf.lexical c) ts types →
      Edge first first (origins style u (Leaf.lexical c) ts) → Specializes (O.pull u) c ts → Transfer c (recur ts u)

  private
    inspect : ∀ c a → Choice (Transfer c a)
    inspect c (unread _) = miss
    inspect c emit = hit finish
    inspect c (recur ts u) = do
      h ← arguments miss (Leaf.lexical c) ts types
      edge ← license first first (origins style u (Leaf.lexical c) ts)
      ready ← verify (O.pull u) c h
      hit (repeat h edge ready)

    certify : ∀ c → Choice (Transfer c (Leaf.action c))
    certify c = inspect c (Leaf.action c)

  permitted : Choice (Suffix style × All (λ c → Transfer c (Leaf.action c)) Sites.leaves)
  permitted = then-match (prepare style) λ layout →
    then-match (gather certify Sites.leaves) (λ edges → hit (layout , edges))
  decreases = terminate

  -- One entry to the actual ordered caller. The choice of a return
  -- site is computed, including the original fallback after a failed
  -- guard. There is no free choice of a row or of a local result.
  record Frame : Set where
    constructor enter-at
    field
      args mates : Env
      valid : Envs base (R.Query.Γ problem) args mates

    point : Point
    point = first , sizes types args mates

    private
      result′ = delivers valid

    answer = fst result′
    trace = fst (snd result′)
    selected = snd (snd (snd result′))
    open Dispatch.Selected selected public using (site; position; locals; provenance; enters; returns)
    action = Leaf.action site

  private
    values : Envs base (map (λ a → a , free) as) ρ ξ → Values as ρ ξ
    values {as = []} nil′ = no-values
    values {as = _ ∷ tail} (extend r _ h) = actual r (values {as = tail} h)

  record Jump (p q : Frame) : Set where
    constructor jump
    field
      actuals : List Term
      change : O.Change
      recursive : Frame.action p ≡ recur actuals change
      supplied : Specializes (O.pull change) (Frame.site p) actuals
      evaluated : Evaluated (Frame.locals p) types actuals (Frame.args q)
      smaller : Call (Frame.point q) (Frame.point p)
      same : O.project (O.pull change) (Frame.answer p) (Frame.answer q) ≡ Frame.answer p

  data Trace (p : Frame) : Set where
    done-at : Frame.action p ≡ emit → Trace p
    resume-at : ∀ {q} → Jump p q → Trace q → Trace p

  module Verified (ready : Witness permitted) (safe : Witness decreases) where
    suffix : Suffix style
    suffix = fst (extract permitted ready)
    private
      Next : Frame → Set
      Next p = (Frame.action p ≡ emit) ⊎ (Σ Frame (Jump p))

      select-next : ∀ p {a} → Transfer (Frame.site p) a → Frame.action p ≡ a → Next p
      select-next p finish eq = inl eq
      select-next p (repeat {ts = ts} {u = u} h edge pass) eq =
        inr (q , jump ts u eq pass I.left-run down same)
        where
        open Frame p
        module I = Total.Same.Inputs h provenance
        q = enter-at I.xs I.ys (free-env I.typed)
        down : Call (Frame.point q) point
        down = use {h = first} {f = first}
          {x = sizes types args mates} {y = sizes types I.xs I.ys}
          {gs = origins style u (Leaf.lexical site) ts} edge (prepared I.typed)
          (trailing (columns style u) {n = sizes types args mates} (padded (values {as = types} valid)) h I.typed I.bounds)

        same : O.project (O.pull u) answer (Frame.answer q) ≡ answer
        same = pass (Dispatch.Selected.actual selected) provenance I.left-run (Frame.valid q) returns (Frame.trace q)

      next : ∀ p → Next p
      next p = select-next p (snd (extract permitted ready) (Frame.position p)) refl

      derive : ∀ p → Acc Call (Frame.point p) → Trace p
      derive p (below smaller) with next p
      ... | inl eq = done-at eq
      ... | inr (q , j) = resume-at j (derive q (smaller _ (Jump.smaller j)))

    terminates : ∀ p → Trace p
    terminates p = derive p (extract decreases safe _)

    -- Accumulate the index map in execution order. A constant
    -- pullback keeps its saved value across every further call.
    private
      finish-trace : ∀ {p} (origin : Value) (a : O.Pull) →
        O.project a origin (Frame.answer p) ≡ origin → Trace p →
        Dispatch.Finished plan Sites.leaves (Frame.args p) origin (Frame.answer p)
      finish-trace {p} v a e (done-at h) = Dispatch.direct-call (Frame.valid p) (Frame.selected p)
        (Sites.written (Frame.position p)) a e h
      finish-trace {p} v a e (resume-at {q} j h) =
        let b = O.pull (Jump.change j)
            next-eq = O.through a b {x = v} {y = Frame.answer p} {z = Frame.answer q} e (Jump.same j)
        in Dispatch.recursive-call (Frame.valid p) (Frame.selected p)
          (Sites.written (Frame.position p)) a e (Jump.recursive j) (Jump.evaluated j)
          (Jump.same j) (finish-trace v (O.compose a b) next-eq h)

    completes : Dispatch.Completion plan Sites.leaves
    completes = Dispatch.completion λ {ρ} h r →
      let p = enter-at _ _ h in subst (λ v → Dispatch.Finished plan Sites.leaves ρ v v)
        (unique (Dispatch.Selected.whole (Frame.selected p)) r)
        (finish-trace (Frame.answer p) O.inherit refl (terminates p))

    certified = Client.certify proof completes

    -- For a recursive Id proof, run the same trace backwards on the
    -- other endpoint. Its recursive result can differ syntactically
    -- from the first. Only an actual refl closes both obligations.
    module Equation (by-id : style ≡ by-identity) (rhs : Term) (ok : Witness (check-at miss (R.Query.Γ problem) rhs (R.Query.carrier problem))) where
      right-typed = extract (check-at miss (R.Query.Γ problem) rhs (R.Query.carrier problem)) ok
      module Right = Endpoint rhs right-typed
      open Right using (Law)
      private
        Goal : Frame → Set
        Goal p = (run rhs (Frame.args p) ▷ []) ↝ (return (Frame.answer p) ▷ [])

      module Proven (certificate : All Right.Claim Sites.leaves) where
        private
          premise : ∀ p → Law (Frame.site p) (Frame.action p)
          premise p = Right.sound (Frame.site p) (certificate (Frame.position p))

          stable : ∀ {p q} → Jump p q → Frame.answer q ≡ Frame.answer p
          stable {p} {q} j =
            let at-site : Layout.change (Frame.action p) ≡ O.preserve
                at-site = subst Suffix by-id suffix (Sites.written (Frame.position p))
                frozen = trans (sym (cong Layout.change (Jump.recursive j))) at-site
            in subst (λ u → O.project (O.pull u) (Frame.answer p) (Frame.answer q) ≡ Frame.answer p)
              frozen (Jump.same j)

          induction : ∀ {p} → Trace p → Goal p
          induction {p} (done-at e) =
            subst (Law (Frame.site p)) e (premise p)
              (Dispatch.Selected.actual (Frame.selected p)) (Frame.valid p) (Frame.returns p)
          induction {p} (resume-at {q} j rest) =
            subst (Law (Frame.site p)) (Jump.recursive j) (premise p)
              (Dispatch.Selected.actual (Frame.selected p)) (Frame.valid p) (Frame.provenance p)
              (Jump.evaluated j) (subst (λ v → (run rhs (Frame.args q) ▷ []) ↝ (return v ▷ []))
                (stable j) (induction rest))

        question = R.query types (R.Query.carrier problem) (R.Query.left-end problem) rhs (R.Query.witness problem)
        private
          module Full = R.Review m D direct question

        all-inputs : Envs base (R.Query.Γ problem) ρ ξ → Σ Value (Full.RunsAt ρ)
        all-inputs h = let p = enter-at _ _ h in
          Frame.answer p , Frame.trace p , induction (terminates p) , Dispatch.Selected.whole (Frame.selected p)

        universal : Full.Universal
        universal = Full.proven (R.with-right m Sites.typed right-typed) all-inputs
