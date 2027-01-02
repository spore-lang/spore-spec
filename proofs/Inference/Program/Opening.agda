{-# OPTIONS --safe --without-K #-}

-- Refine the caller and lexical locals together. A constructor pattern
-- supplies its shape; every capture and every unmentioned projection
-- gets a distinct fresh slot. No later tests are guessed by this pass.
open import Foundation
open import Data.Dickson using (Fin)
import Inference.Program.Operands as O
open import Inference.Program.Syntax
open import Inference.Program.Flow using (Table)
import Inference.Program.Replay as R

module Inference.Program.Opening {m : ℕ} (D : Language.Program (Fin m))
    (direct : Table m) (q : R.Query m) where

module Q = R.Query q
open Language (Fin m)
open import Inference.Program.Patterns using (Context; free; Fits)
open import Inference.Program.Typing D direct using
  (Has; bind′; match′; Branches; finish; plain; guarded; Conditions; body′; test′)
open R.Review m D direct q using (Typed; module Typed; typecheck; RunsAt; Universal; proven)
open import Inference.Program.Rank D using (Envs; base; Related; yield; sizes)
import Inference.Program.Substitution D as Sub
import Inference.Program.Facts D as Facts
import Inference.Program.Progress D as Progress
import Inference.Program.Returns (Fin m) as Rtn
import Inference.Program.Execution D as E
import Inference.Program.Delivery as Delivery
module Dispatch = Delivery D direct q
open import Inference.Program.Frames D direct q public hiding (module Q)
open import Inference.Program.Factor (Fin m) using (Prior; initial; after)
open import Inference.Program.Machine D using (run; _▷_; _↝_; return; complete; Stack)
open import Inference.Program.Transparency D using (Access; unrestricted)
open Scope
open Measurement
open Entrance

private
  _>>=_ = then-match

-- Traverse the typing derivation once. The returned selector sends
-- a real execution to one of the same written sites with a concrete
-- substitution for that site's caller, captures and test results.
module Collect (boundary : Access) (fuel : ℕ) (typed : Typed) where
  module Run = Dispatch.Checked typed
  open Measure boundary fuel typed

  mutual
    sites : ∀ {Γ t} (path : List ℕ) (s : Scope Γ) (plan : Rtn.Shape t) → Has miss Γ t Q.carrier →
      Choice (Dispatch.Collected (Rtn.labels path plan) (Dispatch.Body s path plan))
    sites {Γ} {t} path s (Rtn.terminal a) h = hit (Dispatch.site (leaf path a Γ s t h fuel))
    sites path s (Rtn.binding plan) (bind′ x h) = do
      m ← read s x
      next ← sites path (bind-local _ (range m) (value m)) plan h
      hit (Run.binding x m next)
    sites path s (Rtn.split {x = t} plan) (match′ x bs _) = do
      m ← read s x
      more ← rows path (range m) t (value m) initial 0 plan bs
      hit (Run.split x m more)

    rows : ∀ {Γ a g d bs ms} (path : List ℕ) (s : Scope Γ) (t : Term) (v : Value) (ks : Prior)
      (i : ℕ) (plan : Rtn.Branches bs) → Branches miss Γ a g Q.carrier d bs ms →
      Choice (Dispatch.Collected (Rtn.indices path i plan) (Dispatch.Alternatives s t v ks a g path i plan))
    rows {Γ} {a} {g} path s t v ks i Rtn.end′ finish = hit (Dispatch.empty-rows {a = a} {g = g})
    rows path s t v ks i (Rtn.row plan ps) (plain {p = p} {Δ = Δ} f h rest) = do
      z ← open-test s t v ks p Δ
      hs ← sites (path ++ (i ∷ [])) (inner z) plan h
      ts ← rows path s t v (after ks p) (suc i) ps rest
      hit (Dispatch.row f z (Dispatch.commit hs) ts)
    rows path s t v ks i (Rtn.row plan ps) (guarded {p = p} {Δ = Δ} f h rest) = do
      z ← open-test s t v ks p Δ
      hs ← guards (path ++ (i ∷ [])) (inner z) plan h
      ts ← rows path s t v ks (suc i) ps rest
      hit (Dispatch.row f z hs ts)

    guards : ∀ {Γ gs t} (path : List ℕ) (s : Scope Γ) (plan : Rtn.Shape t) → Conditions miss Γ gs t Q.carrier →
      Choice (Dispatch.Collected (Rtn.labels path plan) (Dispatch.Guards s path gs plan))
    guards path s plan (body′ h) = then-match (sites path s plan h) (hit ∘ Dispatch.commit)
    guards path s plan (test′ {x = u} {p = p} {Δ = Δ} x f gs) = do
      m ← read s x
      z ← open-test (range m) u (value m) initial p Δ
      next ← guards path (inner z) plan gs
      hit (Run.condition x m f z next)

open import Evidence.Decision using (Witness; extract)

open import Data.Decision using (All; accepts; position?)
import Evidence.Matrix as M

-- A callback, a direct refl and an inductive call all visit the same
-- source prefix. Only the two index judgments vary. Never treat a
-- failed search (miss) as a negative conversion decision.
module Checks (L R′ : Leaf → Set) (decide : ∀ c → ℕ → Choice (Dec (L c) × Dec (R′ c))) where
  Observation = List Ty × Bool × Bool

  Claim : Leaf → Set
  Claim c = L c × R′ c

  module Test (c : Leaf) where
    Left = L c
    Right = R′ c

    observation : Dec Left → Dec Right → Observation
    observation x y = map fst (Leaf.context c) , accepts x , accepts y

    passed-report : Claim c → Observation
    passed-report (p , q) = observation (yes p) (yes q)

    record Failure : Set where
      constructor refused
      field
        x : Dec Left
        y : Dec Right
        refute : ¬ Claim c
      report = observation x y

    judge : ℕ → Choice (Claim c ⊎ Failure)
    judge n with decide c n
    ... | miss = miss
    ... | hit (yes p , yes q) = hit (inl (p , q))
    ... | hit (no h , v) = hit (inr (refused (no h) v λ e → h (fst e)))
    ... | hit (yes p , no h) = hit (inr (refused (yes p) (no h) λ e → h (snd e)))

  -- A refusal certifies the entire checked prefix, including the
  -- first bad arm. No comparison is required on the unvisited suffix.
  data Prefix : List Leaf → Set where
    error-at : ∀ {c cs} → Test.Failure c → Prefix (c ∷ cs)
    passed : ∀ {c cs} → Claim c → Prefix cs → Prefix (c ∷ cs)

  failed-path : ∀ {xs} → Prefix xs → List ℕ
  failed-path (error-at {c} _) = Leaf.path c
  failed-path (passed _ rest) = failed-path rest

  failed-report : ∀ {xs} → Prefix xs → List Observation
  failed-report (error-at e) = Test.Failure.report e ∷ []
  failed-report (passed {c} p rest) = Test.passed-report c p ∷ failed-report rest

  refute : ∀ {xs} → Prefix xs → ¬ All Claim xs
  refute (error-at e) all = Test.Failure.refute e (all here)
  refute (passed _ rest) all = refute rest (λ i → all (there i))

  private
    scan : ℕ → ∀ xs → Choice (All Claim xs ⊎ Prefix xs)
    scan n [] = hit (inl λ ())
    scan n (c ∷ cs) with Test.judge c n
    ... | miss = miss
    ... | hit (inr e) = hit (inr (error-at e))
    ... | hit (inl p) with scan n cs
    ...   | miss = miss
    ...   | hit (inr ps) = hit (inr (passed p ps))
    ...   | hit (inl ps) = hit (inl λ { here → p ; (there i) → ps i })

    observe : ∀ xs → All Claim xs → List Observation
    observe [] _ = []
    observe (c ∷ cs) h = Test.passed-report c (h here) ∷ observe cs (λ p → h (there p))

  check-all : ℕ → ∀ cs → Choice (All Claim cs)
  check-all n cs = do
    inl p ← scan n cs
      where (inr _) → miss
    hit p

  module AtSites (n : ℕ) (leaves : List Leaf) where
    Converted = All Claim leaves
    private
      check-prefix : Choice (Prefix leaves)
      check-prefix = do
        inr e ← scan n leaves
          where (inl _) → miss
        hit e

    verify : Witness (check-all n leaves) → Converted
    verify = extract (check-all n leaves)

    reject : Witness check-prefix → Prefix leaves
    reject = extract check-prefix

    report : Converted → List Observation
    report = observe leaves

-- The endpoints share the refined caller. The argument of refl is
-- evaluated in the larger scope, with pattern captures and let slots.
module ReviewAt (boundary : Access) (plan : Rtn.Shape Q.witness) where
  data Conclusion : Set where
    identity : Conclusion
    indexed : ℕ → Q.left-end ≡ Q.right-end → Conclusion

  form : Conclusion → E.Form
  form identity = E.binary
  form (indexed n _) = E.family n

  module AtLeaf (c : Leaf) where
    open Leaf c
    lhs = run Q.left-end (inputs frame) ▷ []
    rhs = run Q.right-end (inputs frame) ▷ []
    arg = run argument (locals frame) ▷ []
    open Facts.Compare boundary (facts frame) allowance lhs rhs arg public

    cancels : ∀ h → Reduced.cancellable (form h)
    cancels identity = tt
    cancels (indexed _ e) = cong (λ t →
      reduce (Facts.target (Facts.index-view boundary (facts frame) allowance (run t (inputs frame) ▷ [])))) e

    terminates : Typed → ∀ σ {η} → Envs base context (Sub.env σ (locals frame)) η → Terminates σ
    terminates d σ e =
      let _ , u = outer-env (retained frame) σ e
      in Typed.Total.terminates d (Typed.lhs-ok d) u , Typed.Total.terminates d (Typed.rhs-ok d) u ,
         Typed.Total.terminates d typing e

    module Under (σ : ℕ → Value) (k : Stack) = E.Goal (Sub.plug σ k lhs)
      (Sub.plug σ k rhs) (Sub.plug σ k arg)

  module Log = Checks AtLeaf.Left AtLeaf.Right (λ c → AtLeaf.examine c position?)
  open Log public using (Prefix; failed-path; failed-report; refute; check-all)

  Collection = Dispatch.Collected (Rtn.labels [] plan) (Dispatch.Body start [] plan)

  gather : ℕ → Typed → Choice Collection
  gather n t = Collect.sites boundary n t [] start plan (number-witness t)

  source : ℕ → Choice (Typed × Collection)
  source n = do
    typed ← typecheck
    cs ← gather n typed
    hit (typed , cs)

  -- Work abstractly over the collected sites so proof checking never
  -- needs to unfold the search for a typing derivation.
  module Evidence (typed : Typed) (leaves : List Leaf) (deliver : Dispatch.Body start [] plan leaves) where
    choose : ∀ {ρ ξ} → Envs base Q.Γ ρ ξ → Dispatch.Route (sizes Q.types ρ ξ) leaves ρ (Dispatch.root plan ρ)
    choose e = deliver (begin e) (number-inputs e)
    -- The ordered index program is not itself an execution of k.
    -- A nonrecursive layout finishes at its first selected site.
    -- A recursive one must also justify every intervening call.
    Completion = Dispatch.Completion plan leaves

    paths = map Leaf.path leaves
    positions = map Dispatch.label leaves
    Converted = All AtLeaf.Claim leaves

    later : Converted → ∀ {c} → At c leaves → ∀ σ k → AtLeaf.Required c σ → AtLeaf.Instantiated c σ k
    later proof {c} e = AtLeaf.commutes c (proof e)

    module Return (h : Conclusion) where
      -- Check the complete application at every written site before
      -- any substitution for a free family. Cancellation is used
      -- only for this rigid spine, never for a supplied function.
      Checked = All (λ c → AtLeaf.Reduced.Result c (form h)) leaves

      build : Converted → Checked
      build ok {c} i = AtLeaf.Reduced.application c (form h) (ok i)

      recover : Checked → Converted
      recover ok {c} i = AtLeaf.Reduced.indices c (form h) (AtLeaf.cancels c h) (ok i)

      denied : Prefix leaves → ¬ Checked
      denied p ok = refute p (recover ok)

      substitute : Checked → ∀ {c} → At c leaves → ∀ σ k → AtLeaf.Required c σ →
        AtLeaf.Under.Result c σ k (form h)
      substitute ok {c} i σ k e =
        AtLeaf.Under.application c σ k (form h) (later (recover ok) i σ k e)

    -- Recover the leading index from the result and type any
    -- earlier argument at its own prefix. This also works backwards
    -- when the checker rejects the first dependent parameter.
    prefix-at : ∀ {n} (same : Q.left-end ≡ Q.right-end) →
      Return.Checked (indexed n same) → ∀ j → Return.Checked (indexed j same)
    prefix-at {n} same h j = Return.build (indexed j same) (Return.recover (indexed n same) h)

    -- A call to k(i , p₀ , …) and a recursive call returning the
    -- same family visit the dependent checks in declaration order.
    -- A prefix of j forwarded arguments has its own rigid family.
    -- A refusal at B₀(i) leaves every following field unvisited.
    module Parameters (n : ℕ) (same : Q.left-end ≡ Q.right-end) where
      private
        Entry : Leaf → ℕ → Set
        Entry c j = AtLeaf.Reduced.Result c (E.family j)

        accept : ∀ c → AtLeaf.Claim c → ∀ j → Entry c j
        accept c p j = AtLeaf.Reduced.application c (E.family j) p

        decline : ∀ c → Log.Test.Failure c → ¬ Entry c 0
        decline c p h = Log.Test.Failure.refute p
          (AtLeaf.Reduced.indices c (E.family 0) (AtLeaf.cancels c (indexed 0 same)) h)

        -- The jth application uses family j and the fields at slots
        -- 0 … j-1, in exactly the order used by Execution.extend.
        Application = ℕ × List ℕ × Bool
        applications : ℕ → List ℕ → List Application
        applications zero xs = (length xs , xs , true) ∷ []
        applications (suc k) xs =
          (length xs , xs , true) ∷ applications k (xs ++ (length xs ∷ []))

        successes = applications n []
        failure : List Application
        failure = (0 , [] , false) ∷ []

      data Visits : List Leaf → List (List Application) → Set where
        done : Visits [] []
        checked : ∀ {c cs log} → (∀ j → Entry c j) → Visits cs log →
          Visits (c ∷ cs) (successes ∷ log)
        stopped : ∀ {c cs} → ¬ Entry c 0 → Visits (c ∷ cs) (failure ∷ [])

      Trace = Visits leaves

      private
        positives : ∀ cs → (∀ j → All (λ c → Entry c j) cs) → Visits cs (map (λ _ → successes) cs)
        positives [] h = done
        positives (c ∷ cs) h = checked (λ j → h j here) (positives cs (λ j i → h j (there i)))

        prefix : ∀ {cs} → Prefix cs → List (List Application)
        prefix (Log.error-at _) = failure ∷ []
        prefix (Log.passed _ ps) = successes ∷ prefix ps

      complete-check : Return.Checked (indexed n same) → Trace (map (λ _ → successes) leaves)
      complete-check p = positives leaves (prefix-at same p)

      failed-check : ∀ {cs} (p : Prefix cs) → Visits cs (prefix p)
      failed-check (Log.error-at {c} e) = stopped (decline c e)
      failed-check (Log.passed {c} p ps) = checked (accept c p) (failed-check ps)

    -- Every completed execution yields the actual instantiation of
    -- one of these open judgments. Its hypotheses are consequences of
    -- the tests taken by this run, even for a suspended recursive call.
    module Reached {ρ v n} (s : Dispatch.Selected n leaves ρ (Dispatch.root plan ρ) v) where
      open Dispatch.Selected s
      open Instance actual
      module Site = AtLeaf site

      required : Site.Required slots
      required = Site.enough slots valid (Site.terminates typed slots
        (subst (λ η → Envs base (Leaf.context site) η related) (sym locals-ok) fits))

      under : ∀ h → Return.Checked h → ∀ k → Site.Under.Result slots k (form h)
      under h c k = Return.substitute h c position slots k required

      Steps : Term → Set
      Steps t = (run t ρ ▷ []) ↝ (return v ▷ [])

      -- Use the original operand run, not a second traversal of the
      -- branches or a symbolic premise about the endpoints.
      convert : Converted → Steps Q.left-end × Steps Q.right-end
      convert c =
        let l , r , _ = Site.finish (c position) slots required
              (subst (λ η → (run (Leaf.argument site) η ▷ []) ↝ (return v ▷ [])) (sym locals-ok) returns)
            transport = λ t → subst (λ η → (run t η ▷ []) ↝ (return v ▷ [])) caller-ok
        in transport Q.left-end l , transport Q.right-end r

    module Sound (c : Converted) where
      private
        variable ρ ξ : Env

      -- The typed program supplies a run for any related input. There
      -- is no depth, example assignment or fuel bound on this theorem.
      delivers : Envs base Q.Γ ρ ξ → Σ Value λ v →
        ((run Q.left-end ρ ▷ []) ↝ (return v ▷ [])) ×
        ((run Q.right-end ρ ▷ []) ↝ (return v ▷ [])) ×
        Dispatch.Selected (sizes Q.types ρ ξ) leaves ρ (Dispatch.root plan ρ) v
      delivers e with Typed.Total.evaluate typed (Typed.witness-ok typed) e
      ... | yield v _ p _ _ =
        let s = choose e (complete p)
            l , r = Reached.convert s c
        in v , l , r , s

      all-inputs : Envs base Q.Γ ρ ξ → Σ Value (RunsAt ρ)
      all-inputs e =
        let v , l , r , s = delivers e
        in v , l , r , Dispatch.Selected.whole s

      universal : Universal
      universal = proven typed all-inputs

    -- One pair of assignments at the same lexical site gives the
    -- semantics of all six computations. Each pair can now be cut at
    -- arbitrary earlier states, even under different client policies.
    module AtPair (proof : Converted) {c} (i : At c leaves) (σ τ : ℕ → Value)
        (a : AtLeaf.Required c σ) (b : AtLeaf.Required c τ)
        (e : Envs base (Leaf.context c)
          (Sub.env σ (locals (Leaf.frame c))) (Sub.env τ (locals (Leaf.frame c)))) where
      private
        module L = AtLeaf c
        by-σ = later proof i σ [] a
        by-τ = later proof i τ [] b

      argument-pair = Typed.Total.preserve typed (Leaf.typing c) e
      left-pair = Progress.Trace.convert argument-pair (fst by-σ) (fst by-τ)
      right-pair = Progress.Trace.convert argument-pair (snd by-σ) (snd by-τ)

      complete-pair : Σ Value λ v → Σ Value λ w → L.After σ v × L.After τ w × Related Q.carrier v w
      complete-pair = let open Progress.Preserved in
        lhs argument-pair , rhs argument-pair ,
        (run-l left-pair , run-l right-pair , run-l argument-pair) ,
        (run-r left-pair , run-r right-pair , run-r argument-pair) ,
        related argument-pair

    related = AtPair.complete-pair

  -- Exposed variants can use the same selector as the source. This
  -- proof needs no enumeration of values or recursion depth.
  derive : ℕ → Typed → Choice Universal
  derive n t = do
    Dispatch.collect cs _ h ← gather n t
    p ← check-all n cs
    hit (Evidence.Sound.universal t cs h p)

  module Sites (n : ℕ) (p : Witness (source n)) where
    typed = fst (extract (source n) p)
    collection = snd (extract (source n) p)
    leaves = Dispatch.Collected.entries collection
    open Evidence typed leaves (Dispatch.Collected.deliver collection) public

    applications : positions ≡ Rtn.labels [] plan
    applications = Dispatch.Collected.exact collection

    written : ∀ {c} → At c leaves → At (Dispatch.label c) (Rtn.labels [] plan)
    written {c} i = subst (At (Dispatch.label c)) applications (mapped Dispatch.label i)
      where open import Evidence.Matrix using (mapped)

    private
      immediate : ∀ a → Choice (a ≡ Rtn.emit)
      immediate Rtn.emit = hit refl
      immediate (Rtn.block _) = miss
      immediate (Rtn.recur _ _) = miss
      immediate (Rtn.unread _) = miss

    direct-sites : Choice (All (λ p → fst (snd p) ≡ Rtn.emit) (Rtn.labels [] plan))
    direct-sites = M.gather (λ p → immediate (fst (snd p))) (Rtn.labels [] plan)

    simple : Witness direct-sites → Completion
    simple ok = Dispatch.completion λ e r →
      let s = choose e r
          i = written (Dispatch.Selected.position s)
      in Dispatch.direct-call e s i O.inherit refl (extract direct-sites ok i)

    open Log.AtSites n leaves public using (verify; reject; report)
    open Log public using (failed-path; failed-report; refute)

    -- Only an actual suspended comparison at the reported site can
    -- refute the collection. A failed search has no such consequence.
    stuck : ∀ {c} → At c leaves → Witness (AtLeaf.obstructed c position? n) → ¬ Converted
    stuck {c} e h all = extract (AtLeaf.obstructed c position? n) h (all e)

module Review = ReviewAt unrestricted (Rtn.all Q.witness)
