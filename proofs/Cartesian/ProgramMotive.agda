{-# OPTIONS --safe --without-K --two-level #-}

-- Reify Id in the logical field interface of ExpressionModel. Each of
-- the three fields is calculated independently by typed evaluation on
-- the kernel caller. Only the comparison uses the branch certificate.
open import Foundation
open import Evidence.Decision using (Witness; extract)
open import Evidence.Matrix using (gather)
open import Data.Dickson using (Fin)
open import Inference.Program.Syntax
open import Inference.Program.Flow using (Table)
open import Cartesian.ProgramData
import Inference.Program.Arms as Arms
import Inference.Program.Family as Family
import Inference.Program.Replay as R
import Model as M
import Syntax as K

module Cartesian.ProgramMotive {m : ℕ} (D : Language.Program (Fin m))
    (direct : Table m) (q : R.Query m) {d : ℕ}
    ⦃ I : Inputs (R.Query.types q) ⦄ ⦃ A : Layout (R.Query.carrier q) ⦄
    (checked : Arms.Checked D direct q d) where

open Arms.Checked checked public using (local-conversions; local-context; local-commutes; local-related)
open Arms.Checked checked using (symbolic; module Sites)

open Language (Fin m)
open R.Query q hiding (ρ)
open Arms D direct q using (Focus; original; goal)
open import Inference.Program.Machine D
open import Inference.Program.Rank D using (yield; Envs; base)
open import Inference.Program.Typing D direct using (Has)
open import Inference.Program.Patterns using (Context)
open import Inference.Program.Opening D direct q using (Leaf; module Leaf; module Scope)
import Inference.Program.Substitution D as S
open Caller D
open Values {m} (context I)
open Checked D

Input = M.Env (context I)
Output = M.interpret (ty A)

private
  open R.Review.Typed Sites.typed using (module Total)
    renaming (lhs-ok to hl; rhs-ok to hr)

  inputs : Input → Env
  inputs γ = fst (arguments I γ)

  eligible : ∀ γ → Envs base Γ (inputs γ) (inputs γ)
  eligible γ = snd (arguments I γ)

  RunsIn : Term → Env → Value → Set
  RunsIn t ρ v = (run t ρ ▷ []) ↝ (return v ▷ [])

  -- The endpoints see the original caller. Only the witness can see
  -- captures, let slots and bindings from the successful guards.
  Together : ∀ {X : Set} → (X → Input) → Term → (X → Env) → Set
  Together {X} caller t scope = (x : X) → Σ Value λ v →
    RunsIn left-end (inputs (caller x)) v × RunsIn right-end (inputs (caller x)) v ×
    RunsIn t (scope x) v

  module Field {X : Set} (caller : X → Input) {Ξ : Context} {t : Term}
      (h : Has miss Ξ t carrier) (scope : X → Env)
      (ok : ∀ x → Envs base Ξ (scope x) (scope x)) where
    Steps : ∀ x → Output (caller x) → Set
    Steps x a = RunsIn t (scope x) (encode A (caller x) a)

    compute : ∀ x → Σ (Output (caller x)) (Steps x)
    compute x =
      let yield _ _ p _ r = Total.evaluate h (ok x)
          a , e = reflect A (caller x) r
      in a , subst (RunsIn t (scope x)) (sym e) (complete p)

    val : ∀ x → Output (caller x)
    val x = fst (compute x)

    agrees : ∀ x {v} → RunsIn t (scope x) v → encode A (caller x) (val x) ≡ v
    agrees x = unique (snd (compute x))

-- Reify the same three separately evaluated fields for whole terms,
-- exposed branches and individual local arguments. The only difference
-- is the index and its map back to the original caller.
module Identify {X : Set} (caller : X → Input) {Ξ : Context} {t : Term}
    (h : Has miss Ξ t carrier) (scope : X → Env)
    (ok : ∀ x → Envs base Ξ (scope x) (scope x))
    (together : Together caller t scope) where
  private
    module L = Field caller hl (inputs ∘ caller) (λ x → eligible (caller x))
    module R′ = Field caller hr (inputs ∘ caller) (λ x → eligible (caller x))
    module Z = Field caller h scope ok

  Δ = K._▻_ K.ε (K.payload X)
  assignment : K.Tm Δ (K.payload X)
  assignment = K.cast (K.sub-payload K.wk) K.top

  same : ∀ x → (L.val x ≡ Z.val x) × (R′.val x ≡ Z.val x)
  same x with together x
  ... | v , l , r , z =
    let w = sym (Z.agrees x z)
    in faithful A (caller x) (trans (L.agrees x l) w) ,
       faithful A (caller x) (trans (R′.agrees x r) w)

  lhs rhs argument : K.Tm Δ (K.field-type (Output ∘ caller) assignment)
  lhs = K.field-value L.val assignment
  rhs = K.field-value R′.val assignment
  argument = K.field-value Z.val assignment

  target = K.Id lhs rhs
  source = K.refl argument

  private
    evidence : ∀ x → L.val x ≡ R′.val x
    evidence x =
      let p , q = same x
      in trans p (trans (M.sound source (tt , x)) (sym q))

  proof : K.Tm Δ target
  proof = K.cast (K.rev (K.field-id L.val R′.val assignment)) (K.field-value evidence assignment)

  module Natural {g} {Ω : K.Ctx g} (σ : K.Sub Ω Δ) (η : M.Env Ω) where
    x = M.sound (K._⟨_⟩ assignment σ) η
    γ = caller x

    sound : M.interpret (K._[_] target σ) η
    sound = M.sound (K._⟨_⟩ proof σ) η

    commutes : L.Steps x (M.sound (K._⟨_⟩ lhs σ) η) ×
      R′.Steps x (M.sound (K._⟨_⟩ rhs σ) η) ×
      Z.Steps x (M.sound (K._⟨_⟩ argument σ) η)
    commutes = snd (L.compute x) , snd (R′.compute x) , snd (Z.compute x)

module AtArm {u : Term} (focus : Focus witness u) where
  open Family D direct (goal u) using (module Proof; module Sound)
  open Sound (symbolic focus) using (all-inputs)
  open R.Review.Typed (Proof.typed (symbolic focus)) using () renaming (witness-ok to hz)

  open Identify id hz inputs eligible (λ γ → all-inputs (eligible γ)) public

module Ordered = AtArm original

-- Use the open conversions themselves. A local assignment supplies
-- only typed slots. Recover the caller from the actual lexical suffix.
module Local (c : Leaf) where
  private
    open Leaf c using (frame)
    vars : (ℕ → Value) → Env
    vars τ = S.env τ (Scope.locals frame)

  record Assignment : Set where
    constructor instantiate
    field
      slots : ℕ → Value
      typed : Envs base (Leaf.context c) (vars slots) (vars slots)

    private
      restored = reconstruct I (Leaf.caller-related c slots slots typed)

    caller : Input
    caller = fst restored

    fits : S.env slots (Scope.inputs frame) ≡ inputs caller
    fits = sym (snd restored)

  -- Closed examples need only the slot map. This is the same check
  -- used for the caller samples and counterexamples in Family.
  private
    open Family D direct q using (data-env)
    check-slots : (τ : ℕ → Value) → Choice (Envs base (Leaf.context c) (vars τ) (vars τ))
    check-slots τ = data-env (Leaf.context c) (vars τ)

  sample : ∀ τ → Witness (check-slots τ) → Assignment
  sample τ h = instantiate τ (extract (check-slots τ) h)

  scope : Assignment → Env
  scope = vars ∘ Assignment.slots

  -- Independent of the local conversion and of any reachability proof.
  -- Replay requires a typed instance even for a shadowed branch.
  candidate : Choice Assignment
  candidate = then-match (check-slots τ) (λ e → hit (instantiate τ e))
    where
    open Family D direct q using (suggest)
    τ = suggest d (Scope.inputs frame)

module AtSite {c : Leaf} (i : At c Sites.leaves) where
  open Local c public
  private
    open Assignment

    agree : Together caller (Leaf.argument c) scope
    agree a with local-related i (slots a) (slots a) (typed a)
    ... | v , _ , (l , r , z) , _ = v ,
      subst (λ ρ → RunsIn left-end ρ v) (fits a) l ,
      subst (λ ρ → RunsIn right-end ρ v) (fits a) r , z

  open Identify caller (Leaf.typing c) scope typed agree public

  -- The independently computed local result agrees with the entire
  -- witness (original) and with every exposure at that same caller.
  agrees-with : ∀ {g} {Ω : K.Ctx g} (σ : K.Sub Ω Δ) (η : M.Env Ω)
    {u} (focus : Focus witness u) →
    M.sound (K._⟨_⟩ argument σ) η ≡ M.sound (AtArm.argument focus) (tt , Natural.γ σ η)
  agrees-with σ η focus = trans (sym (fst (same (Natural.x σ η))))
    (fst (AtArm.same focus (Natural.γ σ η)))

-- A separate obligation for the observed data examples. The universal
-- proof above neither consults nor restricts itself to these instances.
private
  populate = gather Local.candidate Sites.leaves

examples : Witness populate → ∀ {c} (i : At c Sites.leaves) → AtSite.Assignment i
examples h i = extract populate h i

open Ordered public using (Δ; assignment)
