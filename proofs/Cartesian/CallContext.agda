{-# OPTIONS --safe --without-K --two-level #-}

-- An accepted trace and its open kernel reduction refer to the same
-- declaration, substitution and actual caller positions.
module Cartesian.CallContext where

open import Cartesian.CallReplay
open import Cartesian.CallDefinitions using (module Compile; module Shape)
open import Cartesian.CallLocals public using (module Caller)
open Shape public using (Builds; type-param; value-param; id-param; list-body; var-body; skip; found; past)
open import Agda.Primitive using (SSet; SSetω)
import Syntax as K

module ForContext (Γ : List Code) where
  open Caller Γ
  open Compile Γ T value proof public using (build; readback; Reads; is-id; is-type; as-local; as-list)

  -- Match the classifier, the ordered endpoints and the exact local
  -- key. No comparison of interpreted elements or proofs is needed.
  data Reflects (t : Code) (v : Choice Value) : {A : K.Ty Δ lzero} → K.Tm Δ A → SSetω where
    empty-at : ∀ {u} → list ∙ u ≡ t → hit (nil u) ≡ v → Reflects t v (K.nil {A = T u})
    value-at : ∀ {u x h} → u ≡ t → hit (named x) ≡ v → Reflects t v (value u x h)
    proof-at : ∀ {u x y h k q e} → id-type ∙ u ∙ x ∙ y ≡ t → hit (named q) ≡ v →
      Reflects t v (proof u x y h k q e)

  reflect : ∀ {t v A} {x : K.Tm Δ A} → Reads t v x → Reflects t v x
  reflect (as-list _ e p) = empty-at e p
  reflect (as-local (is-type _) _ e p) = value-at e p
  reflect (as-local (is-id _ _) _ e p) = proof-at e p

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
        ForContext.Reflects Γ (specialized c) (reduced c) (Applied.reduced s)

  exact : ∀ {Γ key a o} (h : Trace Γ key p a o) → Exact h
  exact {Γ} {key} {a} h = agree
    (λ s → ForContext.reflect Γ (ForContext.readback Γ p ⦃ plan ⦄ key a (fst s) (snd s)))

elaborate : ∀ p → ⦃ _ : Builds p ⦄ → Elaborated p
elaborate p ⦃ d ⦄ = compiled d

instance
  from-declaration : ∀ {Γ p} → ⦃ d : Builds p ⦄ → Realization Γ p
  from-declaration {Γ} {p} ⦃ d ⦄ = Elaborated.schema (elaborate p ⦃ d ⦄) Γ
