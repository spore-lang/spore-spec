{-# OPTIONS --safe --without-K --two-level #-}

-- Resolve the selected branch and its bindings, then use the same
-- kernel construction for each site and for the ordered program.
open import Foundation
open import Evidence.Decision using (Witness; extract)
open import Data.Dickson using (Fin)
open import Inference.Program.Syntax
open import Inference.Program.Flow using (Table)
open import Cartesian.ProgramData
import Inference.Program.Arms as Arms
import Inference.Program.CallTrace as CallTrace
import Inference.Program.Invocation as Invocation
import Inference.Program.Operands as O
import Cartesian.ProgramFields as Terms
import Inference.Program.Family as Family
import Inference.Program.Replay as R
import Inference.Program.Transparency as Visibility
import Inference.Program.Returns as Returns
import Kernel.Pattern as Fields
import Kernel.Arguments as Arguments
import Model as M
import Syntax as K

module Cartesian.ProgramMotive {m : ℕ} (D : Language.Program (Fin m))
    (direct : Table m) (q : R.Query m)
    ⦃ I : Inputs (R.Query.types q) ⦄ ⦃ A : Layout (R.Query.carrier q) ⦄
    {plan : Returns.Shape (Fin m) (R.Query.witness q)} {boundary : Visibility.Access D}
    (verified : Arms.For.Client.Certified D direct q plan boundary) where

open Arms.For.Client.Certified verified using (declaration; completion)
open Arms.For.Client.Checked declaration public using (local-conversions; local-context; local-commutes; local-related; delivers)
open Arms.For.Client.Checked declaration using (module Sites)

open Language (Fin m)
open R.Query q hiding (ρ)
open Arms.For D direct q plan using (Focus; goal; bound) renaming (Proof to Exposures)
open import Inference.Program.Machine D
open import Inference.Program.Rank D using (Envs; base)
open import Inference.Program.Opening D direct q using (Leaf; module Leaf; module Scope; module ReviewAt; module Dispatch)
import Inference.Program.Substitution D as S
open import Inference.Program.Facts D using (module Fact)
open Caller D
open Values {m} (context I)
open Checked D

private
  module Interpretation = Terms D direct q Sites.typed
  open Interpretation using (apply-id; inputs; eligible; RunsIn; Together; reify)
  open R.Review.Typed Sites.typed using () renaming (rhs-ok to hr)
open Interpretation public using (Input; Output; module Identify)

module AtArm (symbolic : Exposures) {u : Term} (focus : Focus plan u) =
  Interpretation.Whole (symbolic focus)

module Ordered = Interpretation.Whole (Sites.Sound.universal local-conversions)

private module History = CallTrace D q plan

-- Recover the operand actually selected by the ordered program at the
-- substituted input. Its environment includes exactly the captures
-- installed by the successful tests, even after several failed rows.
module Selection (endpoint′ : Term) (result-proof : Dispatch.Covers endpoint′)
    {g} {Ω : K.Ctx g} (σ : K.Sub Ω Ordered.Δ) (η : M.Env Ω) where
  private
    module N = Ordered.Natural σ η
    completed = Dispatch.Completion.finish completion (eligible N.γ) (snd (snd N.commutes))
  applies = Dispatch.Finished.applies completed
  calls = Dispatch.Finished.calls completed
  recorded = Dispatch.Finished.checked completed result-proof

  -- Retain the entire sequence of calls through a further assignment
  -- to open machine slots, with the selected sites and their captures.
  module Later (τ : ℕ → Value) where
    private module L = History.Later τ
    replayed = L.replay-all recorded
    same-calls : ∀ {rhs v es} → History.Chain rhs v (S.env τ (inputs N.γ)) es → es ≡ map L.change calls
    same-calls = L.same-calls recorded

    same-sites : ∀ {rhs v es} → History.Chain rhs v (S.env τ (inputs N.γ)) es →
      map History.Entry.source es ≡ map History.Entry.source calls
    same-sites = L.same-sites recorded

  -- Work over the typed invocations directly. Looking up a call by
  -- normalizing a membership proof can unfold the entire termination
  -- argument, even if the client needs only one field of its result.
  Invocation = Dispatch.Invocation plan Sites.leaves
    (encode A N.γ (M.sound (K._⟨_⟩ Ordered.argument σ) η))
  invocations = Dispatch.Finished.invocations completed

  module Along (inv : Invocation) where
    open Dispatch.Invocation inv using (admissible; selection; reindex)
    open Dispatch.Selected selection public
    open Sites.Reached selection public using (required; under)
    written = Sites.written position
    caller = reconstruct I admissible

    private
      computed = reify N.γ (Leaf.typing site) fits

    -- Keep the local machine operand even if its current family
    -- ignores it. Apply the index map accumulated from the source.
    local-index = fst computed
    private original-index = M.sound (K._⟨_⟩ Ordered.argument σ) η
    actual-index = O.project reindex original-index local-index

    same-index : actual-index ≡ original-index
    same-index = faithful A N.γ
      (trans (O.project-map (encode A N.γ) reindex original-index local-index)
        (trans (cong (O.project reindex (encode A N.γ original-index)) (unique (snd computed) returns))
          (Dispatch.Invocation.aligns inv)))

  private
    read : Invocation → Input × Output N.γ
    read i = fst (Along.caller i) , Along.actual-index i

    observe : Input × Output N.γ → Env × Output N.γ
    observe (γ , x) = inputs γ , x

    expected-at : History.Entry → Env × Output N.γ
    expected-at e = History.Entry.caller e , M.sound (K._⟨_⟩ Ordered.argument σ) η

    compare : ∀ steps → map observe (map read steps) ≡ map expected-at (map Dispatch.Invocation.event steps)
    compare [] = refl
    compare (i ∷ is) = cong₂ _∷_ (cong₂ _,_ (snd (Along.caller i)) (Along.same-index i)) (compare is)

  -- The input changes along the trace. The index is the one used to
  -- type the original dependent arguments at every single call.
  readings = map read invocations

  readback : map observe readings ≡ map expected-at calls
  readback = compare invocations

  open Along (Dispatch.Finished.last completed) public

module Selected = Selection right-end (Sites.Sound.universal local-conversions)

-- A nontrivial recursive application has its own source term. Read
-- it from the completed ordered execution, not the original k.
module Recursive (s : O.Signature) (suffix : Returns.Suffix.Typed (Fin m) s plan) where
  module Replay = Invocation D q s suffix

  module Given {ρ ξ} (h : Envs base Γ ρ ξ) where
    private
      visit = delivers h
      done′ = Dispatch.Completion.finish completion h (Dispatch.Selected.whole (snd (snd (snd visit))))
    output-index = fst visit
    calls = Dispatch.Finished.calls done′
    chain = Dispatch.Finished.checked done′ (Sites.Sound.universal local-conversions)
    open Replay.Applied chain public

  -- Keep a closed observation small. It reads the index, the source
  -- actions and the complete result of this one invocation.
  module Sample {ρ ξ} (h : Envs base Γ ρ ξ) = Given h using (output-index; visits; children; actual)

  module AtCaller {g} {Ω : K.Ctx g} (σ : K.Sub Ω Ordered.Δ) (η : M.Env Ω) where
    private module S′ = Selected σ η
    open Replay.Applied S′.recorded public

    expected-index = M.sound (K._⟨_⟩ Ordered.lhs σ) η
    aligned : S′.actual-index ≡ expected-index
    aligned = trans S′.same-index (M.sound (K._⟨_⟩ Ordered.aligns σ) η)

    -- All the independently reconstructed prefixes use the same
    -- leading index, even when the field values change at each step.
    prefix-at : ∀ i → S′.Along.actual-index i ≡ expected-index
    prefix-at i = trans (S′.Along.same-index i) (M.sound (K._⟨_⟩ Ordered.aligns σ) η)

    -- Interpret an entire application at the independently recovered
    -- index of any reached call. Transport the whole input package at
    -- once, including the dependent domains of the replacement functions.
    private
      Indices = Output (Ordered.Natural.γ σ η)

      called-at : ∀ {inv : S′.Invocation} {is} → At inv is →
        At (Dispatch.Invocation.event inv) (map Dispatch.Invocation.event is)
      called-at here = here
      called-at (there i) = there (called-at i)

    module Indexed {ℓ k} (X : Indices → Set ℓ) (d : ∀ a → X a)
        (P : ∀ a → ℕ → List (X a) → X a → Set k)
        {xs : List (X expected-index)} {f : O.Algebra (X expected-index)}
        (p : Replay.Run.Typed.Initial (d expected-index) (P expected-index) xs f) where
      private
        Start : Indices → Set (ℓ ⊔ k)
        Start a = Σ (List (X a)) λ ys → Σ (O.Algebra (X a)) (Replay.Run.Typed.Initial (d a) (P a) ys)
        initial : Start expected-index
        initial = xs , f , p
        module AppliedAt (a : Indices) (u : Start a) = With (d a) (P a) (snd (snd u))

        transport : ∀ a (eq : a ≡ expected-index) →
          subst X eq (AppliedAt.value a (subst Start (sym eq) initial)) ≡ AppliedAt.value expected-index initial
        transport .expected-index refl = refl

      module AtSite {inv : S′.Invocation} (i : At inv S′.invocations) where
        actual-index = S′.Along.actual-index inv
        same = prefix-at inv
        private
          module Call = AppliedAt actual-index (subst Start (sym same) initial)
        open Call.AtStep (Replay.position (called-at i)) public
        open Call public using (from-source; preserves; computes)
        returns : subst X same Call.value ≡ AppliedAt.value expected-index initial
        returns = transport actual-index same

  -- In the small payload fragment reify both computations and the
  -- proof that they coincide. The preceding theorem also works at
  -- arbitrary levels and for each further substitution of open data.
  module Kernel (X : Input → Set) (d : ∀ γ → X γ)
      (P : (γ : Input) → Output γ → ℕ → List (X γ) → X γ → Set)
      (xs : ∀ γ → List (X γ)) (f : ∀ γ → O.Algebra (X γ))
      (valid : ∀ γ → Replay.Run.Typed.Initial (d γ) (P γ (M.sound Ordered.lhs (tt , γ))) (xs γ) (f γ)) where
    private
      module App (γ : Input) = AtCaller.With K.ident (tt , γ) (d γ)
        (P γ (M.sound Ordered.lhs (tt , γ))) (valid γ)

      read-term : ∀ γ → X γ
      read-term γ = O.Eval.value (d γ) (f γ) (xs γ) (AtCaller.actual K.ident (tt , γ))

      denotes : ∀ γ → read-term γ ≡ App.value γ
      denotes γ = App.computes γ

      returns : ((γ : Input) → X γ) → Input → Set
      returns v γ = P γ (M.sound Ordered.lhs (tt , γ)) (O.count s) (App.inferred γ) (v γ)

    open Ordered using (Δ; assignment)
    source-result = K.field-value read-term assignment
    returned = K.field-value App.value assignment
    source-typed : K.Tm Δ (K.field-type (returns read-term) assignment)
    source-typed = K.field-value (λ γ → App.from-source γ) assignment
    typed : K.Tm Δ (K.field-type (returns App.value) assignment)
    typed = K.field-value (λ γ → App.preserves γ) assignment

    conversion : K.Tm Δ (K.Id source-result returned)
    conversion = K.cast (K.rev (K.field-id read-term App.value assignment)) (K.field-value denotes assignment)

    module After {g} {Ω : K.Ctx g} (σ : K.Sub Ω Δ) (η : M.Env Ω) where
      source-preserves = M.sound (K._⟨_⟩ source-typed σ) η
      preserves = M.sound (K._⟨_⟩ typed σ) η
      computes : M.sound (K._⟨_⟩ source-result σ) η ≡ M.sound (K._⟨_⟩ returned σ) η
      computes = M.sound (K._⟨_⟩ conversion σ) η

-- Attach the one open observation to all the calls, including the
-- recursive ones. Its right endpoint is the original one even when
-- the first pass of the inductive proof used the left side twice.
private
  module Source (rhs : Term) = Arms.For.Client D direct
    (R.query types carrier left-end rhs witness) plan boundary

module Observed (endpoint′ : Term) (result-proof : Dispatch.Covers endpoint′)
    (observation : Source.Observation endpoint′)
    {g} {Ω : K.Ctx g} (σ : K.Sub Ω Ordered.Δ) (η : M.Env Ω) where
  open Selection endpoint′ result-proof σ η public
  open Arms.For.Client.Observation observation public using (module AccessLog)

  module Replies (inv : Invocation) where
    private
      module Answers = Arms.For.Client.Observation.AtResult observation result-proof
        (Dispatch.Invocation.admissible inv) (Dispatch.Invocation.runs inv result-proof)
    open Answers public using (lhs; rhs; operand; preserves)
    open Answers.Force (ground A) public

module Equation (endpoint′ : Term) (result-proof : Dispatch.Covers endpoint′) where
  open Interpretation.Whole result-proof public
  module Chosen = Observed endpoint′ result-proof

module Chosen = Observed right-end (Sites.Sound.universal local-conversions)

-- This is a real application, even if several earlier sites made
-- recursive calls. Reify the final operand in the original family.
module Application {g j} {Ω : K.Ctx g} (σ : K.Sub Ω Ordered.Δ)
    (C : K.Ty (K._▻_ Ω (K._[_] Ordered.domain σ)) j) where
  open Ordered.Indexed σ C public

  module After {h} {Ξ : K.Ctx h} (τ : K.Sub Ξ Ω) (η : M.Env Ξ) where
    private
      γ = M.substitute τ η
    open Selected σ γ public

    aligned : actual-index ≡ M.sound (K._⟨_⟩ expected τ) η
    aligned = trans same-index (M.sound (K._⟨_⟩ Ordered.aligns σ) γ)

    at-site : Section → M.interpret C (γ , M.sound (K._⟨_⟩ expected τ) η)
    at-site k = M.id-elim (λ a _ → M.interpret C (γ , a))
      (M.sound (K._⟨_⟩ k τ) η actual-index) aligned

    from-site : (k : Section) → at-site k ≡ M.sound (K._⟨_⟩ (call k) τ) η
    from-site k = trans (apply-id (λ a → M.interpret C (γ , a)) (M.sound k γ) aligned)
      (sym (computes k τ η))

-- The computed index may determine an entire dependent suffix.
-- Supply each component at the type obtained from the previous ones.
-- Transport only once, at the partially applied callback. This works
-- even if later components contain types or equality witnesses.
module WithFields (n : ℕ) (same-end : left-end ≡ right-end)
    {g i d j} {Ω : K.Ctx g} (σ : K.Sub Ω Ordered.Δ)
    {B : K.Ty (K._▻_ Ω (K._[_] Ordered.domain σ)) i} {Ψ : K.Ctx d}
    (tail : Fields.Fields (K._▻_ Ω (K._[_] Ordered.domain σ)) B Ψ)
    (length-ok : Fields.arity tail ≡ n) (C : K.Ty Ψ j) where
  private
    module Return = ReviewAt boundary plan
    checks : ℕ → Return.Conclusion
    checks j = Return.indexed j same-end
    suffix-type = Fields.arrows tail C
    module Index = Ordered.Indexed σ suffix-type

  -- Tie the kernel telescope to the same number of arguments checked
  -- at every return site, before transporting along the leading index.
  checked-fields : Sites.Return.Checked (checks (Fields.arity tail))
  checked-fields = subst (λ j → Sites.Return.Checked (checks j)) (sym length-ok)
    (Sites.Return.build (checks n) local-conversions)

  -- The callback body is usable in the open context of the remaining
  -- arguments, before a caller supplies any of them.
  module Bind (k : Index.Section) = Arguments.Callback Index.expected tail
    {D = C} k (Index.call k) (Index.computes k)
    (λ τ η → Application.After.at-site σ suffix-type τ η k)
    (λ τ η → Application.After.from-site σ suffix-type τ η k)
    renaming (module Open to After)

  module Supply (k : Index.Section) = Bind.Supply k

-- Use the open conversions themselves. A local assignment supplies
-- typed slots and the equations actually used in this branch.
-- Recover the caller from the actual lexical suffix.
module Local (c : Leaf) where
  private
    open Leaf c using (frame)
    module Site = ReviewAt.AtLeaf boundary plan c
    vars : (ℕ → Value) → Env
    vars τ = S.env τ (Scope.locals frame)

  record Assignment : Set where
    constructor instantiate
    field
      slots : ℕ → Value
      typed : Envs base (Leaf.context c) (vars slots) (vars slots)
      equations : Site.Required slots

    private
      restored = reconstruct I (Leaf.caller-related c slots slots typed)

    caller : Input
    caller = fst restored

    fits : S.env slots (Scope.inputs frame) ≡ inputs caller
    fits = sym (snd restored)

  -- Replay also checks the suspended results against the supplied
  -- slots. No assumption about a branch outcome is taken on trust.
  private
    open Family D direct q using (data-env)
    check-slots : (ℕ → Value) → Choice Assignment
    check-slots τ = then-match (data-env (Leaf.context c) (vars τ)) λ h →
      then-match (Site.check τ (Site.terminates Sites.typed τ h)) λ e → hit (instantiate τ h e)

  sample : ∀ τ → Witness (check-slots τ) → Assignment
  sample τ = extract (check-slots τ)

  scope : Assignment → Env
  scope = vars ∘ Assignment.slots

  -- Even a shadowed branch needs a typed instance unless its actual
  -- assumptions are provably inconsistent.
  candidate : Choice Assignment
  candidate = suggest bound (map fst (Leaf.context c) ++ map Fact.type needed)
    (Scope.locals frame ++ map Fact.result′ needed) check-slots
    where
    open Family D direct q using (suggest)
    needed = Site.required-facts

  -- This is stronger than failure to find an example. It rules out
  -- the equations used by the local comparison at any future input.
  Excluded = ∀ σ → ¬ Site.Required σ

  unavailable : Excluded → ¬ Assignment
  unavailable ne a = ne _ (Assignment.equations a)

  unselected : Excluded → ∀ {ρ v n} (s : Dispatch.Selected n Sites.leaves ρ (Dispatch.root plan ρ) v) →
    ¬ (Dispatch.Selected.site s ≡ c)
  unselected ne s e =
    subst (λ d → ∀ σ → ¬ ReviewAt.AtLeaf.Required boundary plan d σ)
      (sym e) ne _ (Sites.Reached.required s)

  Evidence = Assignment ⊎ Excluded

  inspect : Choice Evidence
  inspect with Site.inconsistent
  ... | hit ne = hit (inr ne)
  ... | miss = then-match candidate (hit ∘ inl)

module AtSite {c : Leaf} (i : At c Sites.leaves) where
  open Local c public
  written = Sites.written i
  private
    open Assignment

    agree : Together right-end caller (Leaf.argument c) scope
    agree a with local-related i (slots a) (slots a) (equations a) (equations a) (typed a)
    ... | v , _ , (l , r , z) , _ = v ,
      subst (λ ρ → RunsIn left-end ρ v) (fits a) l ,
      subst (λ ρ → RunsIn right-end ρ v) (fits a) r , z

  open Identify hr caller (Leaf.typing c) scope typed agree public

  -- The independently computed local result agrees with the entire
  -- witness (original) and with every exposure at that same caller.
  agrees-with : ∀ {g} {Ω : K.Ctx g} (σ : K.Sub Ω Δ) (η : M.Env Ω)
    (symbolic : Exposures) {u} (focus : Focus plan u) →
    M.sound (K._⟨_⟩ argument σ) η ≡ M.sound (AtArm.argument symbolic focus) (tt , Natural.γ σ η)
  agrees-with σ η symbolic focus = trans (sym (fst (same (Natural.x σ η))))
    (fst (AtArm.same symbolic focus (Natural.γ σ η)))

-- A separate obligation for the observed data examples. The universal
-- proof above neither consults nor restricts itself to these instances.
private
  open import Evidence.Matrix using (gather)
  populate = gather Local.inspect Sites.leaves

module Examples (ok : Witness populate) where
  evidence : ∀ {c} (i : At c Sites.leaves) → AtSite.Evidence i
  evidence = extract populate ok

  instances : ∀ {c} (i : At c Sites.leaves) → Dec (AtSite.Assignment i)
  instances i with evidence i
  ... | inl a = yes a
  ... | inr ne = no (AtSite.unavailable i ne)

  reached : ∀ {ρ v n} (s : Dispatch.Selected n Sites.leaves ρ (Dispatch.root plan ρ) v) →
    AtSite.Assignment (Dispatch.Selected.position s)
  reached s with evidence (Dispatch.Selected.position s)
  ... | inl a = a
  ... | inr ne = abort (Local.unselected _ ne s refl)

open Ordered public using (Δ; assignment)
