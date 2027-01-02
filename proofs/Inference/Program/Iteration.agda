{-# OPTIONS --safe --without-K #-}

-- Structural calls of a dependent declaration. The data program
-- computes the indices. A recursive action keeps the arguments and
-- any expression waiting for the result. Reentry checks the leading
-- index under later substitutions, and the suffix checks that use.
open import Foundation
open import Data.Dickson using (Fin; first)
open import Inference.Program.Syntax
open import Inference.Program.Flow using (Table; Matrix; graph; source; module Edges) renaming (position to axis)
import Data.Matrix as Matrix
import Inference.Program.Arms as Arms
import Inference.Program.Transparency as Visibility
import Inference.Program.Returns as Returns
import Inference.Program.Operands as O
import Inference.Program.Transfers as T
import Inference.Program.Branch as B
import Inference.Program.CallTrace as History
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
open import Inference.Program.Patterns using (Context; Origin; free; input-at; under-input; from-fields; module Scope)
open Scope {Fin m} using (origin)
open import Evidence.Decision using (Witness; extract)
open import Evidence.Matrix using (gather)
open import Data.Decision using (All; position?)
open import Inference.Program.StateEquality D position? using (terms-eq)
import Inference.Program.BranchSharing as Sharing
open import Data.WellFounded using (Acc; below; WF)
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
  columns (dependent s) (O.provide _ ts bs _) = map field-slot ts ++ map (operation-slot (O.count s)) bs
  columns by-identity (O.provide _ _ _ _) = []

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
    unchanged (O.provide _ _ _ _) = miss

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
    inspect c (Layout.block _) = miss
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

  -- The same measured edge is used by an immediate transfer and
  -- by every individual request in a branching computation.
  record Arrival (p q : Frame) (ts : List Term) (u : O.Change) : Set where
    constructor arrive
    field
      supplied : Specializes (O.pull u) (Frame.site p) ts
      evaluated : Evaluated (Frame.locals p) types ts (Frame.args q)
      smaller : Call (Frame.point q) (Frame.point p)
      same : O.project (O.pull u) (Frame.answer p) (Frame.answer q) ≡ Frame.answer p

  descend : ∀ p {ts u} → Transfer (Frame.site p) (recur ts u) → Σ Frame λ q → Arrival p q ts u
  descend p {ts} {u} (repeat h edge pass) = q , arrive pass I.left-run down same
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

  record Jump (p q : Frame) : Set where
    constructor jump
    field
      actuals : List Term
      change : O.Change
      recursive : Frame.action p ≡ recur actuals change
      arrival : Arrival p q actuals change
    open Arrival arrival public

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
      select-next p h@(repeat {ts = ts} {u = u} _ _ _) eq =
        let q , a = descend p h in inr (q , jump ts u eq a)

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

  -- A caller's graph may include both a strict transfer and a
  -- stationary one. Rule out termination of that size relation at
  -- the actual latter site, independently of any concrete execution.
  module Cycle = R.Cycle m D table first

  private
    Unchanged : List Origin → Set
    Unchanged gs = ∀ i j → ¬ (source gs j ≡ under-input i)

    unchanged? : ∀ gs → Choice (Unchanged gs)
    unchanged? [] = hit λ i j ()
    unchanged? (x ∷ xs) with unchanged? xs
    ... | miss = miss
    unchanged? (under-input _ ∷ xs) | hit h = miss
    unchanged? (free ∷ xs) | hit h = hit λ { i zero () ; i (suc j) → h i j }
    unchanged? (input-at _ ∷ xs) | hit h = hit λ { i zero () ; i (suc j) → h i j }
    unchanged? (from-fields _ _ ∷ xs) | hit h = hit λ { i zero () ; i (suc j) → h i j }

    stationary-call : ∀ {c ts u} → Transfer c (recur ts u) →
      Unchanged (origins style u (Leaf.lexical c) ts) → ¬ WF Call
    stationary-call (repeat _ (a , at-a , claims) _) no-strict =
      Cycle.stationary-edge (a , at-a , flat)
      where
      flat : Flat a
      flat i j eq with Matrix.entry a i j | claims i j | eq
      ... | .strong | h | refl = no-strict (axis i) (axis j) h

  module Branches (s : O.Signature) (mode : B.Mode) (_ : style ≡ dependent s) where
    private
      module C = Layout.Blocks s mode plan
      module H = History D problem plan

      Request : Leaf → List Term → O.Change → Set
      Request c ts u = Transfer c (recur ts u)

      record Ready (c : Leaf) : Set where
        constructor ready-at
        field
          script : B.Code Term
          present : Leaf.action c ≡ Layout.block script
          moves : B.Every (Request c) script
          linked : Sharing.Paths.Linked mode script

      prepare-at : ∀ c a → Leaf.action c ≡ a → Choice (Ready c)
      prepare-at c (Layout.block b) eq = do
        edges ← B.verify {P = Request c} (λ ts u → inspect c (recur ts u)) b
        consistent ← Sharing.check terms-eq mode b
        hit (ready-at b eq edges consistent)
      prepare-at c _ _ = miss

    checks : Choice (C.Typed × All Ready Sites.leaves)
    checks = do
      typed ← C.inspect
      all ← gather (λ c → prepare-at c (Leaf.action c) refl) Sites.leaves
      hit (typed , all)

    module Refusal (ready : Witness checks) where
      -- Both the typed prefix and the non-descending call have
      -- already passed all local conversions and edge checks.
      checked = fst (extract checks ready)

      private
        Bad = (List ℕ × List ℕ) × (¬ WF Call)
        offender : ∀ c → Ready c → Choice Bad
        offender c (ready-at b _ moves _) = do
          ts , u , i , stuck ← B.Search.find b
            (λ ts u → Unchanged (origins style u (Leaf.lexical c) ts))
            (λ ts u → unchanged? (origins style u (Leaf.lexical c) ts)) b (λ i → i)
          hit ((Leaf.path c , B.location i) , stationary-call (moves i) stuck)

        locate : ∀ cs → All Ready cs → Choice Bad
        locate [] _ = miss
        locate (c ∷ cs) hs with offender c (hs here)
        ... | hit p = hit p
        ... | miss = locate cs (hs ∘ there)

        failure = locate Sites.leaves (snd (extract checks ready))

      address : Witness failure → List ℕ × List ℕ
      address p = fst (extract failure p)

      fails : Witness failure → ¬ WF Call
      fails p = snd (extract failure p)

    module Accepted (ready : Witness checks) (safe : Witness decreases) where
      typed = fst (extract checks ready)
      formed = fst typed
      private
        open import Inference.Program.Continuation D using (resume-run)
        endpoint′ = R.Query.right-end problem
        Result : Frame → Set
        Result p = H.Tree s mode endpoint′ (Frame.answer p) (Frame.args p)

        visit : ∀ p → H.Visit endpoint′ (Frame.answer p) (Dispatch.label (Frame.site p)) (Frame.args p) (Frame.locals p)
        visit p =
          let open Frame p
              right-run = fst (snd (snd (delivers valid)))
          in H.visit (Sites.written position) (resume-run trace) (resume-run right-run)
            (Dispatch.Selected.arrived selected) (resume-run returns)

        build : ∀ p → Acc Call (Frame.point p) → Result p
        build p (below smaller) =
          let open Frame p
              ok = snd (extract checks ready) position
              open Ready ok
              checked = subst C.Good present (snd typed (Sites.written position))
              at-body = subst (λ a → H.Visit endpoint′ answer (Leaf.path site , a , Leaf.argument site) args locals)
                present (visit p)
          in H.node at-body (checked , linked) λ i →
            let q , evidence = descend p (moves i)
            in H.down (Frame.args q) (Frame.answer q) (Arrival.evaluated evidence) (Arrival.same evidence)
               (build q (smaller _ (Arrival.smaller evidence)))

      terminates : ∀ p → Result p
      terminates p = build p (extract decreases safe _)

      execute : ∀ {ρ ξ} → Envs base (R.Query.Γ problem) ρ ξ → Σ Value λ v → H.Tree s mode endpoint′ v ρ
      execute valid = let p = enter-at _ _ valid in Frame.answer p , terminates p
