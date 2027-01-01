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

  -- Every field of the dependent suffix is forwarded unchanged,
  -- followed by k. Each column permits a weak link, never a descent.
  copied : ℕ → (ℕ → ℕ) → List Origin
  copied 0 i = []
  copied (suc n) i = input-at (i 0) ∷ copied n (i ∘ suc)

  constant : ∀ c {n : Axes} i → (∀ j → n (i j) ≡ mark unit one one) →
    ∀ j → Holds (source (copied c i) j) n (mark unit one one)
  constant zero i h j = tt
  constant (suc c) i h zero = h 0
  constant (suc c) {n} i h (suc j) = constant c {n} (i ∘ suc) (λ d → h (suc d)) j

  trailing : ∀ c {n : Axes} i → (∀ j → n (i j) ≡ mark unit one one) →
    Arguments miss Γ ts as → Values as xs ys →
    (∀ j → Holds (source (map (origin Γ) ts) j) n (sizes as xs ys j)) →
    ∀ j → Holds (source (map (origin Γ) ts ++ copied c i) j) n (sizes as xs ys j)
  trailing c {n} i h none′ no-values k = constant c {n} i h
  trailing c i h (arg′ _ a) (actual _ r) k zero = k zero
  trailing c {n} i h (arg′ _ a) (actual _ r) k (suc j) =
    trailing c {n} i h a r (λ k′ → k (suc k′)) j

  types = R.Query.types problem

module Client = Arms.For.Client D direct problem plan boundary
open import Inference.Program.Opening D direct problem using (Leaf; module Leaf; module Dispatch)

-- The callback follows the whole dependent suffix. A proof
-- returning Id has exactly the data parameters of the declaration.
data Convention : Set where
  with-fields : ℕ → Convention
  by-identity : Convention

width : Convention → ℕ
width (with-fields n) = suc (n + length types)
width by-identity = length types

private
  origins : Convention → Context → List Term → List Origin
  origins (with-fields n) Γ ts = map (origin Γ) ts ++ copied (suc n) (length types +_)
  origins by-identity Γ ts = map (origin Γ) ts

  links : ∀ style {n : Axes} → (∀ j → n (length types + j) ≡ mark unit one one) →
    Arguments miss Γ ts types → Values types xs ys →
    (∀ j → Holds (source (map (origin Γ) ts) j) n (sizes types xs ys j)) →
    ∀ j → Holds (source (origins style Γ ts) j) n (sizes types xs ys j)
  links (with-fields c) {n} = trailing (suc c) {n} (length types +_)
  links by-identity _ _ _ h = h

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
    repeat : Arguments miss (Leaf.lexical c) ts types →
      Edge first first (origins style (Leaf.lexical c) ts) → Specializes c ts → Transfer c (recur ts)

  private
    inspect : ∀ c a → Choice (Transfer c a)
    inspect c unread = miss
    inspect c emit = hit finish
    inspect c (recur ts) = do
      h ← arguments miss (Leaf.lexical c) ts types
      edge ← license first first (origins style (Leaf.lexical c) ts)
      ready ← verify c h
      hit (repeat h edge ready)

    certify : ∀ c → Choice (Transfer c (Leaf.action c))
    certify c = inspect c (Leaf.action c)

  permitted = gather certify Sites.leaves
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
      recursive : Frame.action p ≡ recur actuals
      supplied : Specializes (Frame.site p) actuals
      evaluated : Evaluated (Frame.locals p) types actuals (Frame.args q)
      smaller : Call (Frame.point q) (Frame.point p)
      same : Frame.answer q ≡ Frame.answer p

  data Trace (p : Frame) : Set where
    done-at : Frame.action p ≡ emit → Trace p
    resume-at : ∀ {q} → Jump p q → Trace q → Trace p

  module Verified (ready : Witness permitted) (safe : Witness decreases) where
    private
      Next : Frame → Set
      Next p = (Frame.action p ≡ emit) ⊎ (Σ Frame (Jump p))

      select-next : ∀ p {a} → Transfer (Frame.site p) a → Frame.action p ≡ a → Next p
      select-next p finish eq = inl eq
      select-next p (repeat {ts = ts} h edge pass) eq =
        inr (q , jump ts eq pass I.left-run down same)
        where
        open Frame p
        module I = Total.Same.Inputs h provenance
        q = enter-at I.xs I.ys (free-env I.typed)
        down : Call (Frame.point q) point
        down = use {h = first} {f = first}
          {x = sizes types args mates} {y = sizes types I.xs I.ys}
          {gs = origins style (Leaf.lexical site) ts} edge (prepared I.typed)
          (links style {n = sizes types args mates} (padded (values {as = types} valid)) h I.typed I.bounds)

        same : Frame.answer q ≡ answer
        same = unique (Frame.trace q) (pass (Dispatch.Selected.actual selected) provenance I.left-run (Frame.valid q) returns)

      next : ∀ p → Next p
      next p = select-next p (extract permitted ready (Frame.position p)) refl

      derive : ∀ p → Acc Call (Frame.point p) → Trace p
      derive p (below smaller) with next p
      ... | inl eq = done-at eq
      ... | inr (q , j) = resume-at j (derive q (smaller _ (Jump.smaller j)))

    terminates : ∀ p → Trace p
    terminates p = derive p (extract decreases safe _)

    -- Retain each actual call. Transport the remaining calls to the
    -- current answer using the equation proved at this jump.
    private
      finish-trace : ∀ {p} → Trace p → Dispatch.Finished plan Sites.leaves (Frame.args p) (Frame.answer p)
      finish-trace {p} (done-at h) = Dispatch.direct-call (Frame.valid p) (Frame.selected p)
        (Sites.written (Frame.position p)) h
      finish-trace {p} (resume-at {q} j h) = Dispatch.recursive-call (Frame.valid p) (Frame.selected p)
        (Sites.written (Frame.position p)) (Jump.recursive j) (Jump.evaluated j)
        (subst (Dispatch.Finished plan Sites.leaves (Frame.args q)) (Jump.same j) (finish-trace h))

    completes : Sites.Completion
    Dispatch.Completion.finish completes {ρ} h r =
      let p = enter-at _ _ h in subst (Dispatch.Finished plan Sites.leaves ρ)
        (unique (Dispatch.Selected.whole (Frame.selected p)) r) (finish-trace (terminates p))

    certified = Client.certify proof completes

    -- For a recursive Id proof, run the same trace backwards on the
    -- other endpoint. Its recursive result can differ syntactically
    -- from the first. Only an actual refl closes both obligations.
    module Equation (rhs : Term) (ok : Witness (check-at miss (R.Query.Γ problem) rhs (R.Query.carrier problem))) where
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

          induction : ∀ {p} → Trace p → Goal p
          induction {p} (done-at e) =
            subst (Law (Frame.site p)) e (premise p)
              (Dispatch.Selected.actual (Frame.selected p)) (Frame.valid p) (Frame.returns p)
          induction {p} (resume-at {q} j rest) =
            subst (Law (Frame.site p)) (Jump.recursive j) (premise p)
              (Dispatch.Selected.actual (Frame.selected p)) (Frame.valid p) (Frame.provenance p)
              (Jump.evaluated j) (subst (λ v → (run rhs (Frame.args q) ▷ []) ↝ (return v ▷ []))
                (Jump.same j) (induction rest))

        question = R.query types (R.Query.carrier problem) (R.Query.left-end problem) rhs (R.Query.witness problem)
        private
          module Full = R.Review m D direct question

        all-inputs : Envs base (R.Query.Γ problem) ρ ξ → Σ Value (Full.RunsAt ρ)
        all-inputs h = let p = enter-at _ _ h in
          Frame.answer p , Frame.trace p , induction (terminates p) , Dispatch.Selected.whole (Frame.selected p)

        universal : Full.Universal
        universal = Full.proven (R.with-right m Sites.typed right-typed) all-inputs
