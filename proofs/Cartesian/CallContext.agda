{-# OPTIONS --safe --without-K --two-level #-}

-- An accepted trace and its open kernel reduction refer to the same
-- declaration, substitution and actual caller positions.
module Cartesian.CallContext where

open import Cartesian.CallReplay
open import Cartesian.Substitution using (dependent-cong)
open import Cartesian.CallDefinitions using (module Compile; module Shape)
open import Cartesian.CallLocals public using (module Caller)
open Shape public using (Builds; type-param; value-param; id-param; list-body; var-body; skip; found; past)
open import Agda.Primitive using (SSet; SSetω)
import Syntax as K
import Model as M

module ForContext (Γ : List Code) where
  open Caller Γ
  open Compile Γ T value proof public using (build; readback; Reads; is-id; is-type; as-local; as-list)

  -- The meaning is an equality in the selected fibre. In particular
  -- the two proofs compared in the last clause have the very same
  -- endpoints, with no transport along an arbitrary universe path.
  module Evaluation {X} (a : Assignment X) where
    open Assignment a
    open Reading a

    Meaning : ∀ {t v A} {z : K.Tm Δ A} → Reads t v z → M.interpret A env → Set
    Meaning (as-list _ _ _) b = b ≡ []
    Meaning (as-local {x = x} (is-type {u} h) e _ _) b = decode u b ≡ local-value u x (h , e)
    Meaning (as-local {x = q} (is-id {u} {x} {y} h k) e _ _) b =
      decode-proof u x y h k b ≡ local-proof u x y h k q e

    evaluates : ∀ {t v A} {b z : K.Tm Δ A} (h : Reads t v z) → K._≃_ b z → Meaning h (M.sound b env)
    evaluates (as-list _ _ _) = at-env
    evaluates (as-local {x = x} (is-type {u} h) e _ _) = returns-value u x (h , e)
    evaluates (as-local {x = q} (is-id {u} {x} {y} h k) e _ _) = returns-proof u x y h k q e

  at-call : ∀ {c d A} {z : K.Tm Δ A} → c ≡ d →
    Reads (specialized c) (reduced c) z → Reads (specialized d) (reduced d) z
  at-call e (as-list h p q) = as-list h (trans p (cong specialized e)) (trans q (cong reduced e))
  at-call e (as-local h k p q) = as-local h k (trans p (cong specialized e)) (trans q (cong reduced e))

-- Only the binder shape is resolved by instance search. Generate both
-- the open implementation and its readback theorem from that same plan.
record Elaborated (p : Program) : SSet where
  constructor compiled
  field
    plan : Builds p

  schema : ∀ Γ → Realization Γ p
  schema Γ = ForContext.build Γ plan

  -- Trace.aligned identifies the ordered sequence of observations.
  -- Each solution, including every row in that sequence, carries the
  -- kernel reduction and its exact correspondence with source readback.
  record Exact {Γ key a o} (h : Trace Γ key p a o) : SSetω where
    constructor agree
    open Trace h public
    module Applied (s : Solution Γ p a) = Application (schema Γ) a s
    field
      checked : ∀ s → let c = reported Γ key p a s in
        ForContext.Reads Γ (specialized c) (reduced c) (Applied.reduced s)

    -- The input to this theorem is a lookup in the actual observation,
    -- not a derivation or a choice of implicit arguments.
    module Row (i : ℕ) {c : Call} (found : lookup i (calls o) ≡ hit c) where
      private entry = recover i found
      solution = fst entry
      position : lookup i steps ≡ hit solution
      position = fst (snd entry)
      matches : reported Γ key p a solution ≡ c
      matches = snd (snd entry)

      open Applied solution public using (term; target; reduces; reflexivity; preserves)
      readback : ForContext.Reads Γ (specialized c) (reduced c) (Applied.reduced solution)
      readback = ForContext.at-call Γ matches (checked solution)

      computes : ∀ {X} (v : Caller.Assignment Γ X) →
        ForContext.Evaluation.Meaning Γ v readback (M.sound term (Caller.Reading.env Γ v))
      computes v = ForContext.Evaluation.evaluates Γ v readback reduces

      -- The transported value is the evaluation of the original
      -- application after substitution, before any kernel reduction.
      after : ∀ {g} {Ω : K.Ctx g} (τ : K.Sub Ω (Caller.Δ Γ)) (γ : M.Env Ω) →
        let open Caller.FromEnv Γ (M.substitute τ γ) in
        ForContext.Evaluation.Meaning Γ assignment readback
          (subst (M.interpret target) roundtrip (M.sound (K._⟨_⟩ term τ) γ))
      after τ γ =
        let open Caller.FromEnv Γ (M.substitute τ γ) in
        subst (ForContext.Evaluation.Meaning Γ assignment readback)
          (sym (dependent-cong (M.sound term) roundtrip)) (computes assignment)

  exact : ∀ {Γ key a o} (h : Trace Γ key p a o) → Exact h
  exact {Γ} {key} {a} h = agree
    (λ s → ForContext.readback Γ p ⦃ plan ⦄ key a (fst s) (snd s))

elaborate : ∀ p → ⦃ _ : Builds p ⦄ → Elaborated p
elaborate p ⦃ d ⦄ = compiled d

instance
  from-declaration : ∀ {Γ p} → ⦃ d : Builds p ⦄ → Realization Γ p
  from-declaration {Γ} {p} ⦃ d ⦄ = Elaborated.schema (elaborate p ⦃ d ⦄) Γ
