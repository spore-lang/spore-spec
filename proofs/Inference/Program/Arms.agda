{-# OPTIONS --safe --without-K #-}

-- All arms must typecheck, including shadowed ones. Client checks their
-- original lexical scopes. Exposure separately proves the reordering
-- used to look for a counterexample. The reordered run can distinguish
-- an unreachable arm but does not establish the source judgment.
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
import Inference.Program.Exposure (Fin m) as Exposure
open import Inference.Program.Transparency D using (Access; unrestricted)

private
  variable
    u b : Term
    ρ ξ η : Env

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

  open Exposure public using (Focus; original; local; nested; this; later)

  goal : Term → R.Query m
  goal u = R.query types carrier left-end right-end u

  Proof : Set
  Proof = ∀ {u} → Focus plan u → F.Proof (goal u)

  private
    _>>=_ = then-match

  search : ℕ → ℕ → Choice Proof
  search d fuel = do
    h ← M.gather (λ t → F.search (goal t) d fuel) (Exposure.variants plan)
    hit λ p → h (Exposure.member p)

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

    -- Keep the exact query and access policy as parameters of the
    -- observation. A projected query with the same left side cannot
    -- stand in for the two endpoints of an identity.
    record Observation : Set where
      no-eta-equality
      constructor observed
      field
        allowance : ℕ
        seen : Witness (Original.Capture.sample allowance)
        displayed : Original.Summary
        printed : Original.report allowance seen ≡ displayed
      private module Read = Original.Replay allowance seen
      module AccessLog = Read.Checked printed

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

      open Read public using (Shared; Retains; saved-replies)
      open AccessLog public using (AgreesOn; recorded)

      -- Reinterpret the original shared reply in a separately typed
      -- and terminating program. Its actual result may be different.
      -- An observation of the new implementation supplies 'recorded',
      -- even when its public wrappers make different requests.
      reuse : Shared → ∀ E edges (policy : Transparency.Access E) k →
        Retains (Transparency.Access.lookup policy) k →
        R.Review.Typed m E edges q → R.Review.Universal m E edges q
      reuse (lz , rz) E edges policy k ((_ , hl , el) , (_ , hr , er) , (_ , hz , ez)) typing =
        R.Review.proven typing all
        where
          module New = Frames E edges q
          module Exec = Machine E
          module Order = Rank E
          module Use = ClientSound E (Transparency.Access.lookup policy) (Transparency.Access.genuine policy)
          open R.Review.Typed typing

          all : ∀ {ρ ξ} → Order.Envs Order.base Γ ρ ξ → Σ Value (R.Review.RunsAt m E edges q ρ)
          all env =
            let open New.Instance (New.begin env)
                _ , l = Total.terminates lhs-ok env
                _ , r = Total.terminates rhs-ok env
                v , h = Total.terminates witness-ok env
                a = Use.after-input slots k (R.Query.ρ q) left-end caller-ok l hl
                c = Use.after-input slots k (R.Query.ρ q) right-end caller-ok r hr
                z = Use.after-input slots k (R.Query.ρ q) witness caller-ok h hz
                left = Use.same-value slots (trans el (trans lz (sym ez))) a z
                right = Use.same-value slots (trans er (trans rz (sym ez))) c z
                at-value = λ j u → Exec._↝_ j (Exec._▷_ (Exec.return u) [])
            in v , subst (at-value _) left l , subst (at-value _) right r , h

      -- When all consulted answers match, derive the same evidence
      -- directly. No new observation or conversion proof is required.
      transfer : Shared → ∀ E edges (policy : Transparency.Access E) →
        AgreesOn (Transparency.Access.lookup policy) →
        R.Review.Typed m E edges q → R.Review.Universal m E edges q
      transfer shared E edges policy eq =
        reuse shared E edges policy allowance (AccessLog.from-answers {Transparency.Access.lookup policy} eq)

      -- Use the value of a given execution. In particular, it can
      -- come from a recursive invocation deep inside the original call.
      module AtResult (p : R.Review.Universal m D direct q) {ρ ξ v}
          (env : Envs base Γ ρ ξ) (steps : R.Review.RunsAt m D direct q ρ v) where
        private
          module Sound = F.Sound q p
          back = reverse-inputs types env
          second-call = Sound.all-inputs back

        peer-value = fst second-call
        open Given.Common env steps public
        module Other = Given.Common back (snd second-call)

        -- Higher-order results remain related. Only at a data carrier
        -- can the caller force all three replies to the very same value.
        preserves : Related carrier v peer-value
        preserves = Sound.related env steps (snd second-call)

        identical : A.Ground carrier → Data v × (v ≡ peer-value)
        identical g = A.observe carrier g preserves

        module Force (g : A.Ground carrier) where
          private actual = fst (identical g)
          left-read = ClientSound.Saved.reads lhs actual
          right-read = ClientSound.Saved.reads rhs actual
          written-read = ClientSound.Saved.reads operand actual
          same = snd (identical g)

      module Converted (p : R.Review.Universal m D direct q) {ρ ξ} (env : Envs base Γ ρ ξ) where
        private first-call = R.Review.Universal.all-inputs p env
        value = fst first-call
        open AtResult p env (snd first-call) public

    module Written (n : ℕ) (seen : Witness (Original.Capture.sample n))
        {view : Original.Summary} (printed : Original.report n seen ≡ view) where
      observation = observed n seen view printed
      open Observation observation public hiding (allowance; seen; printed)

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

    reordered = Exposure.reorders h
    row-order = map snd (Exposure.path h)
    module ProbeAt = Observe u
    typed-at = extract (R.Review.typecheck m D direct (goal u))

    -- Several nested tests may each demand one more list cell,
    -- even when every individual pattern has depth one.
    selected-path = map fst (Exposure.path h)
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
