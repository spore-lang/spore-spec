{-# OPTIONS --safe --without-K --two-level #-}

-- A proof of the three executions at every input suffices for a kernel
-- Id. This also applies when a different implementation supplied the
-- observation. Only typing and evaluation use the current program.
open import Foundation
open import Data.Dickson using (Fin)
open import Inference.Program.Syntax
open import Inference.Program.Flow using (Table)
open import Cartesian.ProgramData
open import Cartesian.ProgramInputs using (Supply)
import Inference.Program.Replay as R
import Model as M
import Syntax as K

module Cartesian.ProgramFields {m : ℕ} (D : Language.Program (Fin m))
    (direct : Table m) (q : R.Query m)
    (caller′ : Supply D (R.Query.types q)) ⦃ A : Layout (R.Query.carrier q) ⦄
    (derivation : R.Review.Typed m D direct q) where

open Language (Fin m)
open R.Query q hiding (ρ)
open import Inference.Program.Machine D
open import Inference.Program.Rank D using (yield; Envs; base)
open import Inference.Program.Typing D direct using (Has)
open import Inference.Program.Patterns using (Context)
open Supply caller′
open Values {m} scope
open Checked D

Input = M.Env scope
Output = M.interpret (ty A)

open R.Review.Typed derivation using (module Total) renaming (lhs-ok to hl)

inputs : Input → Env
inputs γ = fst (send γ)

eligible : ∀ γ → Envs base Γ (inputs γ) (inputs γ)
eligible γ = snd (send γ)

RunsIn : Term → Env → Value → Set
RunsIn t ρ v = (run t ρ ▷ []) ↝ (return v ▷ [])

apply-id : ∀ {i j} {B : Set i} {a b : B} (F : B → Set j)
  (k : ∀ x → F x) (p : a ≡ b) → M.id-elim (λ x _ → F x) (k a) p ≡ k b
apply-id F k refl = refl

reify : ∀ γ {Ξ t ρ ξ} → Has miss Ξ t carrier → Envs base Ξ ρ ξ →
  Σ (Output γ) λ a → RunsIn t ρ (encode A γ a)
reify γ {t = t} {ρ} h e =
  let yield _ _ p _ r = Total.evaluate h e
      a , eq = reflect A γ r
  in a , subst (RunsIn t ρ) (sym eq) (complete p)

-- The endpoints see the original caller. Only the witness can see
-- captures, let slots and bindings from the successful guards.
Together : ∀ {X : Set} → Term → (X → Input) → Term → (X → Env) → Set
Together {X} endpoint′ caller t scope = (x : X) → Σ Value λ v →
  RunsIn left-end (inputs (caller x)) v × RunsIn endpoint′ (inputs (caller x)) v ×
  RunsIn t (scope x) v

private
  module Field {X : Set} (caller : X → Input) {Ξ : Context} {t : Term}
      (h : Has miss Ξ t carrier) (scope : X → Env)
      (ok : ∀ x → Envs base Ξ (scope x) (scope x)) where
    Steps : ∀ x → Output (caller x) → Set
    Steps x a = RunsIn t (scope x) (encode A (caller x) a)

    compute : ∀ x → Σ (Output (caller x)) (Steps x)
    compute x = reify (caller x) h (ok x)

    val : ∀ x → Output (caller x)
    val x = fst (compute x)

    agrees : ∀ x {v} → RunsIn t (scope x) v → encode A (caller x) (val x) ≡ v
    agrees x = unique (snd (compute x))

-- Reify the same three separately evaluated fields for whole terms,
-- exposed branches and individual local arguments. The only difference
-- is the index and its map back to the original caller.
module Identify {endpoint′ : Term} (right-type : Has miss Γ endpoint′ carrier) {X : Set} (caller : X → Input) {Ξ : Context} {t : Term}
    (h : Has miss Ξ t carrier) (scope : X → Env)
    (ok : ∀ x → Envs base Ξ (scope x) (scope x))
    (together : Together endpoint′ caller t scope) where
  private
    module L = Field caller hl (inputs ∘ caller) (λ x → eligible (caller x))
    module R′ = Field caller right-type (inputs ∘ caller) (λ x → eligible (caller x))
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

  domain = K.field-type (Output ∘ caller) assignment
  lhs rhs argument : K.Tm Δ domain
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

  -- This Id witnesses equality of two independently reified values.
  -- The common result supplies the two required conversions. There
  -- is no reflection of Id into judgmental equality.
  aligns : K.Tm Δ (K.Id argument lhs)
  aligns = K.cast (K.rev (K.field-id Z.val L.val assignment))
    (K.field-value (λ x → sym (fst (same x))) assignment)

  -- The family and its section can live in a larger caller context.
  -- This includes a free C and k and permits C to depend on any slot.
  module Indexed {g j} {Ω : K.Ctx g} (σ : K.Sub Ω Δ)
      (C : K.Ty (K._▻_ Ω (K._[_] domain σ)) j) where
    operand = K._⟨_⟩ argument σ
    expected = K._⟨_⟩ lhs σ
    from = K._[_] C (K.single operand)
    to = K._[_] C (K.single expected)

    convert : K.Tm Ω from → K.Tm Ω to
    convert = K.transport-id C (K.cast (K.sub-Id σ) (K._⟨_⟩ aligns σ))

    Section = K.Tm Ω (K.Π _ C)

    call : Section → K.Tm Ω to
    call k = convert (K.app k operand)

    -- Apply the original callback after any further substitution.
    -- In particular this states equality of results in C(goal), even
    -- at a universe level different from that of the index.
    computes : ∀ {h} {Ξ : K.Ctx h} (k : Section) (τ : K.Sub Ξ Ω) (η : M.Env Ξ) →
      M.sound (K._⟨_⟩ (call k) τ) η ≡ M.sound (K._⟨_⟩ k τ) η (M.sound (K._⟨_⟩ expected τ) η)
    computes k τ η = let γ = M.substitute τ η in
      apply-id (λ a → M.interpret C (γ , a)) (M.sound k γ) (M.sound (K._⟨_⟩ aligns σ) γ)

  module Natural {g} {Ω : K.Ctx g} (σ : K.Sub Ω Δ) (η : M.Env Ω) where
    x = M.sound (K._⟨_⟩ assignment σ) η
    γ = caller x

    sound : M.interpret (K._[_] target σ) η
    sound = M.sound (K._⟨_⟩ proof σ) η

    commutes : L.Steps x (M.sound (K._⟨_⟩ lhs σ) η) ×
      R′.Steps x (M.sound (K._⟨_⟩ rhs σ) η) ×
      Z.Steps x (M.sound (K._⟨_⟩ argument σ) η)
    commutes = snd (L.compute x) , snd (R′.compute x) , snd (Z.compute x)

-- A whole proof may choose a different right endpoint (induction)
-- or a different witness (a single exposed arm). Keep the left field
-- and its interpretation fixed across all those choices.
module Whole {rhs′ t : Term}
    (result-proof : R.Review.Universal m D direct (R.query types carrier left-end rhs′ t)) where
  open R.Review.Universal result-proof using (all-inputs) renaming (typed to whole-typing)
  open R.Review.Typed whole-typing using () renaming (rhs-ok to right-type; witness-ok to hz)
  open Identify right-type id hz inputs eligible (λ γ → all-inputs (eligible γ)) public

  -- A recursive computation has two independently typed results.
  -- Both the direct and sum-valued fragments use this kernel Id.
  module Returned (Y : Input → Set) (P : (γ : Input) → Y γ → Set)
      (read finish : (γ : Input) → Y γ)
      (declared : ∀ γ → P γ (read γ)) (preserved : ∀ γ → P γ (finish γ))
      (same-value : ∀ γ → read γ ≡ finish γ) where
    source-result = K.field-value read assignment
    returned = K.field-value finish assignment
    source-typed : K.Tm Δ (K.field-type (λ γ → P γ (read γ)) assignment)
    source-typed = K.field-value declared assignment
    typed : K.Tm Δ (K.field-type (λ γ → P γ (finish γ)) assignment)
    typed = K.field-value preserved assignment
    conversion : K.Tm Δ (K.Id source-result returned)
    conversion = K.cast (K.rev (K.field-id read finish assignment)) (K.field-value same-value assignment)

    module After {g} {Ω : K.Ctx g} (σ : K.Sub Ω Δ) (η : M.Env Ω) where
      source-preserves = M.sound (K._⟨_⟩ source-typed σ) η
      preserves = M.sound (K._⟨_⟩ typed σ) η
      computes : M.sound (K._⟨_⟩ source-result σ) η ≡ M.sound (K._⟨_⟩ returned σ) η
      computes = M.sound (K._⟨_⟩ conversion σ) η
