{-# OPTIONS --safe --without-K #-}

-- All arms must typecheck, including shadowed ones. Client checks their
-- original lexical scopes. A separate test moves each arm in front of
-- its siblings, retaining its guards, telescope and original fallback.
-- The latter may expose a concrete counterexample but cannot replace
-- the source judgment.
open import Foundation
open import Data.Dickson using (Fin)
open import Inference.Program.Syntax
open import Inference.Program.Flow using (Table)
open import Inference.Comparison using (maximum)
import Inference.Program.Replay as R
import Inference.Program.Machine as Machine
import Inference.Program.Rank as Rank
import Inference.Program.Frames as Frames
import Inference.Program.Transparency as Transparency
import Inference.Program.ClientSound as ClientSound

module Inference.Program.Arms {m : ℕ} (D : Language.Program (Fin m))
    (direct : Table m) (q : R.Query m) where

open Language (Fin m)
open R.Query q hiding (ρ)
open import Inference.Program.Machine D
open import Inference.Program.Rank D using (Envs; base; reverse-inputs; Related)
import Inference.Program.Decision D direct as A
open import Inference.Program.Readback (Fin m) using (Data)
open import Evidence.Decision using (Witness; extract)
import Evidence.Matrix as M
import Inference.Program.Substitution D as S
import Inference.Program.Family D direct as F
open import Inference.Program.Literals D using (layers)

import Inference.Program.Opening D direct q as O
import Inference.Program.Requests D as Requests
import Inference.Program.Returns (Fin m) as Rtn
open import Inference.Program.Transparency D using (Access; unrestricted)

private
  variable
    x t u b : Term
    p r : Pattern
    gs hs : Tests
    bs : Rows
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

module For (plan : Rtn.Shape witness) where
  -- Several shallow patterns may consume successive cells. Expose
  -- one more constructor beyond the last nested test. For example,
  -- a guard on the tail may rule out the very last empty suffix.
  private
    beyond : List Rtn.Label → ℕ
    beyond [] = 0
    beyond ((path , _) ∷ rest) = maximum (suc (length path)) (beyond rest)

  bound : ℕ
  bound = maximum (layers left-end right-end witness) (beyond (Rtn.labels [] plan))

  -- A path records precisely which written row to expose. It cannot
  -- enter the argument of an application or invent a guard.
  mutual
    data Focus : ∀ {t} → Rtn.Shape t → Term → Set where
      original : ∀ {s : Rtn.Shape t} → Focus s t
      local : ∀ {s : Rtn.Shape t} → Focus s u → Focus (Rtn.binding {x = x} s) (let-in x u)
      nested : ∀ {s : Rtn.Branches bs} {c} → Pick bs s c → Focus (Rtn.split {x = x} s) (expose x c)

    data Pick (all : Rows) : ∀ {bs} → Rtn.Branches bs → Candidate → Set where
      this : ∀ {s : Rtn.Shape t} {ss : Rtn.Branches bs} → Focus s u →
        Pick all (Rtn.row {p = p} {gs = gs} s ss) (select-body all p gs u)
      later : ∀ {c} {s : Rtn.Shape b} {ss : Rtn.Branches bs} → Pick all ss c →
        Pick all (Rtn.row {p = r} {gs = hs} s ss) (protect r hs b c)

  private
    mutual
      indices : ∀ {s : Rtn.Shape t} → Focus s u → List ℕ
      indices original = []
      indices (local h) = indices h
      indices (nested h) = row-indices 0 h

      row-indices : ∀ {all c} {s : Rtn.Branches bs} → ℕ → Pick all s c → List ℕ
      row-indices i (this h) = i ∷ indices h
      row-indices i (later h) = row-indices (suc i) h

    mutual
      variants : ∀ {t} → Rtn.Shape t → List Term
      variants {t} s = t ∷ children s

      children : ∀ {t} → Rtn.Shape t → List Term
      children (Rtn.terminal _) = []
      children (Rtn.binding {x = x} s) = map (let-in x) (children s)
      children (Rtn.split {bs} {x} ss) = map (expose x) (arms bs ss)

      arms : Rows → ∀ {bs} → Rtn.Branches bs → List Candidate
      arms all Rtn.end′ = []
      arms all (Rtn.row {t = t} {p = p} {gs = gs} s ss) =
        map (select-body all p gs) (variants s) ++ map (protect p gs t) (arms all ss)

    mutual
      member : ∀ {s : Rtn.Shape t} → Focus s u → At u (variants s)
      member original = here
      member (local {x = x} h) with member h
      ... | here = here
      ... | there k = there (M.mapped (let-in x) k)
      member (nested {x = x} h) = there (M.mapped (expose x) (picked h))

      picked : ∀ {all c} {s : Rtn.Branches bs} → Pick all s c → At c (arms all s)
      picked (this h) = M.prefix (M.mapped (select-body _ _ _) (member h))
      picked (later {b = b} {r = r} {hs = hs} {s = s} h) =
        M.suffix (map (select-body _ r hs) (variants s)) (M.mapped (protect r hs b) (picked h))

  goal : Term → R.Query m
  goal u = R.query types carrier left-end right-end u

  Proof : Set
  Proof = ∀ {u} → Focus plan u → F.Proof (goal u)

  private
    _>>=_ = then-match

  search : ℕ → ℕ → Choice Proof
  search d fuel = do
    h ← M.gather (λ t → F.search (goal t) d fuel) (variants plan)
    hit λ p → h (member p)

  verify : ∀ d fuel → Witness (search d fuel) → Proof
  verify d fuel = extract (search d fuel)

  -- A focused sample may reach an arm hidden by an earlier row.
  -- Its third run must execute that exact exposure. An assignment,
  -- policy or log from the original program alone cannot certify it.
  module Observe (u : Term) (boundary : Access) (ξ : Env) where
    private module Observation = Requests.Probe boundary ξ left-end right-end u
    open Observation public hiding (module Calls; module Capture)
    open Observation using (module Calls; module Capture)

    -- All three requests use one typed assignment. The endpoint,
    -- witness and log indices prevent mixing different samples.
    module AtInput (typed : R.Review.Typed m D direct (goal u)) (env : Envs base Γ ξ ξ)
        (n : ℕ) (ok : Witness (Capture.sample n)) where
      private
        open R.Review.Typed typed
        logs = extract (Capture.sample n) ok
        module Run = Total

      lhs = Calls.observes-run n ξ left-end (snd (fst logs)) (Run.terminates lhs-ok env)
      rhs = Calls.observes-run n ξ right-end (snd (fst (snd logs))) (Run.terminates rhs-ok env)
      operand = Calls.observes-run n ξ u (snd (snd (snd logs))) (Run.terminates witness-ok env)

  module Client (boundary : Access) where
    module Local = O.ReviewAt boundary plan
    module Probe = Observe witness boundary

    -- The open Rust probe is taken once. Frames.begin recovers the
    -- actual arguments of any typed caller, including higher-order
    -- values, without running another probe or fixing a sample bound.
    private module Original = Requests.Probe boundary (R.Query.ρ q) left-end right-end witness

    module Written (n : ℕ) (seen : Witness (Original.Capture.sample n)) where
      private module Read = Original.Replay n seen

      module Given {ρ ξ : Env} (env : Envs base Γ ρ ξ) where
        open O.Instance (O.begin env) using (slots; caller-ok)

        -- The source proof gives one common value. Relate the three
        -- recorded replies to that very value, even if all are paused.
        module Common {v} (runs : R.Review.RunsAt m D direct q ρ v) where
          lhs = Read.Lhs.after-input slots caller-ok (fst runs)
          rhs = Read.Rhs.after-input slots caller-ok (fst (snd runs))
          operand = Read.Operand.after-input slots caller-ok (snd (snd runs))

      -- Even on a failed conversion each typed term retains its own
      -- result relation for this pair of callers.
      module Terms (t : R.Review.Typed m D direct q) {ρ ξ} (env : Envs base Γ ρ ξ) where
        open R.Review.Typed t
        open O.Instance (O.begin env) using (slots; caller-ok)
        open O.Instance (O.begin (reverse-inputs types env)) using () renaming (slots to slots′; caller-ok to caller′)

        lhs = Read.Lhs.paired slots slots′ caller-ok caller′ (Total.preserve lhs-ok env)
        rhs = Read.Rhs.paired slots slots′ caller-ok caller′ (Total.preserve rhs-ok env)
        operand = Read.Operand.paired slots slots′ caller-ok caller′ (Total.preserve witness-ok env)

      -- Fresh implementations can change unused public bodies, hidden
      -- definitions and even the termination graph. Check their own
      -- typing and descent. The original three logs and a *shared*
      -- reply suffice to prove their result, with no conversion premise
      -- or claim that the original and replacement return the same value.
      open Read public using (Shared; AgreesOn)

      transfer : Shared → ∀ E edges (policy : Transparency.Access E) →
        AgreesOn (Transparency.Access.lookup policy) →
        R.Review.Typed m E edges q → R.Review.Universal m E edges q
      transfer (lz , rz) E edges policy eq typing = R.Review.proven typing all
        where
          module New = Frames E edges q
          module Exec = Machine E
          module Order = Rank E
          module Use = ClientSound E (Transparency.Access.lookup policy) (Transparency.Access.genuine policy)
          open R.Review.Typed typing

          all : ∀ {ρ ξ} → Order.Envs Order.base Γ ρ ξ → Σ Value (R.Review.RunsAt m E edges q ρ)
          all env =
            let open New.Instance (New.begin env)
                hl , hr , hz = Read.consulted-bodies {ε = Transparency.Access.lookup policy} eq
                _ , l = Total.terminates lhs-ok env
                _ , r = Total.terminates rhs-ok env
                v , h = Total.terminates witness-ok env
                a = Read.Lhs.Replace.after-replacement E policy hl slots caller-ok l
                c = Read.Rhs.Replace.after-replacement E policy hr slots caller-ok r
                z = Read.Operand.Replace.after-replacement E policy hz slots caller-ok h
                at-value = λ j u → Exec._↝_ j (Exec._▷_ (Exec.return u) [])
            in v , subst (at-value _) (Use.determines slots lz a z) l ,
                   subst (at-value _) (Use.determines slots rz c z) r , h

      module Converted (p : R.Review.Universal m D direct q) {ρ ξ} (env : Envs base Γ ρ ξ) where
        private
          module Sound = F.Sound q p
          back = reverse-inputs types env
          first-call = Sound.all-inputs env
          second-call = Sound.all-inputs back

        value = fst first-call
        peer-value = fst second-call
        open Given.Common env (snd first-call) public
        module Other = Given.Common back (snd second-call)

        -- All six replies come from one open observation of the three
        -- terms. Higher-order results remain related. Only at a data
        -- carrier do we conclude that full readback agrees literally.
        preserves : Related carrier value peer-value
        preserves = Sound.related env (snd first-call) (snd second-call)

        identical : A.Ground carrier → Data value × (value ≡ peer-value)
        identical g = A.observe carrier g preserves

    -- The source judgment has no partition bound. A successful
    -- collection and the conversions at exactly its sites suffice.
    record Checked : Set where
      constructor checked
      field
        allowance : ℕ
        opened : Witness (Local.source allowance)
      module Sites = Local.Sites allowance opened
      field
        local-conversions : Sites.Converted

      open Sites.Sound local-conversions public
      open Sites public using (applications; written)
      local-related = Sites.related local-conversions
      local-context = Sites.later local-conversions
      local-commutes = λ {c} i σ → local-context {c} i σ []

    -- Keep the execution indexed by this exact checked declaration.
    -- Construct both fields before specializing the kernel to a source.
    record Certified : Set where
      no-eta-equality
      constructor certify
      field
        declaration : Checked
        completion : Checked.Sites.Completion declaration

    immediate : ∀ n h → Local.Sites.Converted n h →
      Witness (Local.Sites.direct-sites n h) → Certified
    immediate n h p e = certify (checked n h p) (Local.Sites.simple n h e)

  open Client unrestricted public

  module Sound (proof : Proof) where
    module Ordered = F.Sound (goal witness) (proof original)
    open Ordered public using (all-inputs; related; head-result; pointwise)

    -- A successful pattern/guard prefix enters b with bindings η. All
    -- runs return the same value. Each can feed an arbitrary caller,
    -- even one chosen only after the free slots have been instantiated.
    branch-body : Focus plan u → Envs base Γ ρ ξ → (run u ρ ▷ []) ↝ (run b η ▷ []) →
      Σ Value λ v → ∀ σ →
        Runs (run left-end (S.env σ ρ)) (S.val σ v) ×
        Runs (run right-end (S.env σ ρ)) (S.val σ v) ×
        Runs (run b (S.env σ η)) (S.val σ v)
    branch-body {u = u} h e prefix with R.Review.Universal.all-inputs (proof h) e
    ... | v , l , r , z = v , λ σ → S.replay σ l , S.replay σ r , S.replay σ (suffix prefix z)

  -- Refuting the exposed arm refutes the static obligation, even if
  -- the bad arm could never be selected by the ordered evaluator.
  module Branch {u : Term} (h : Focus plan u) where
    open F (goal u) public using (module Sample; Valid; find; module Counterexample)

    module ProbeAt = Observe u
    typed-at = extract (R.Review.typecheck m D direct (goal u))

    -- Several nested tests may each demand one more list cell,
    -- even when every individual pattern has depth one.
    selected-path = indices h
    horizon = maximum bound (length selected-path)

    -- An invalid exposed arm may be shadowed for every caller. In
    -- that case the very input separating its witness from an endpoint
    -- also separates it from the result of the program as written.
    separates : F.Proof q → (c : F.Counterexample (goal u)) →
      let γ = Counterexample.input-values c in
      Σ Value λ v → ((run witness γ ▷ []) ↝ (return v ▷ [])) × (¬ ((run u γ ▷ []) ↝ (return v ▷ [])))
    separates proof c with F.valid q proof _ (Counterexample.well-typed c)
    ... | v , l , r , z = v , z , λ w → Counterexample.conflict c (v , l , r , w)

    refute : ¬ Valid → ¬ Proof
    refute bad p = bad (F.valid (goal u) (p h))

open For (Rtn.all witness) public
