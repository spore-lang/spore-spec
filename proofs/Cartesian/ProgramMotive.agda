{-# OPTIONS --safe --without-K --two-level #-}

-- Reify Id in the logical field interface of ExpressionModel. Each of
-- the three fields is calculated independently by typed evaluation on
-- the kernel caller. Only the comparison uses the branch certificate.
open import Foundation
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

open Arms.Checked checked public using (local-conversions; local-commutes)
open Arms.Checked checked using (symbolic)

open Language (Fin m)
open R.Query q hiding (ρ)
open Arms D direct q using (Focus; original; goal)
open import Inference.Program.Machine D
open import Inference.Program.Rank D using (yield)
open import Inference.Program.Typing D direct using (Has)
open Caller D
open Values {m} (context I)
open Checked D

Input = M.Env (context I)
Output = M.interpret (ty A)

-- The field index is the whole assignment, in particular the same
-- list spine and fallback value for all three terms.
Δ = K._▻_ K.ε (K.payload Input)
assignment : K.Tm Δ (K.payload Input)
assignment = K.cast (K.sub-payload K.wk) K.top

module AtArm {u : Term} (focus : Focus witness u) where
  open Family D direct (goal u) using (module Proof; module Sound)
  open Sound (symbolic focus) using (module Total; all-inputs)
  private
    typed = Proof.typed (symbolic focus)
    hl = fst (snd (snd typed))
    hr = fst (snd (snd (snd typed)))
    hz = snd (snd (snd (snd typed)))

    Begins : Term → Input → State
    Begins t γ = run t (fst (arguments I γ)) ▷ []

    Steps : Term → ∀ γ → Output γ → Set
    Steps t γ x = Begins t γ ↝ (return (encode A γ x) ▷ [])

    field-of : ∀ {t} → Has miss Γ t carrier → ∀ γ → Σ (Output γ) (Steps t γ)
    field-of h γ with Total.evaluate h (snd (arguments I γ))
    ... | yield x y p _ r =
      let a , e = reflect A γ r
      in a , subst (λ v → _ ↝ (return v ▷ [])) (sym e) (complete p)

    val : ∀ {t} → Has miss Γ t carrier → (γ : Input) → Output γ
    val h γ = fst (field-of h γ)

    agrees : ∀ {t v} γ (h : Has miss Γ t carrier) →
      Begins t γ ↝ (return v ▷ []) → encode A γ (val h γ) ≡ v
    agrees γ h p = unique (snd (field-of h γ)) p

  same : ∀ γ → (val hl γ ≡ val hz γ) × (val hr γ ≡ val hz γ)
  same γ with all-inputs (snd (arguments I γ))
  ... | v , l , r , z =
    let w = sym (agrees γ hz z)
    in faithful A γ (trans (agrees γ hl l) w) , faithful A γ (trans (agrees γ hr r) w)

  lhs rhs argument : K.Tm Δ (K.field-type Output assignment)
  lhs = K.field-value (val hl) assignment
  rhs = K.field-value (val hr) assignment
  argument = K.field-value (val hz) assignment

  target = K.Id lhs rhs
  source = K.refl argument

  -- Transport the actual reflexivity proof through both conversions.
  -- Neither the witness nor either endpoint is replaced in advance.
  private
    evidence : ∀ γ → val hl γ ≡ val hr γ
    evidence γ =
      let p , q = same γ
      in trans p (trans (M.sound source (tt , γ)) (sym q))

  proof : K.Tm Δ target
  proof = K.cast (K.rev (K.field-id (val hl) (val hr) assignment)) (K.field-value evidence assignment)

  module Natural {g} {Ω : K.Ctx g} (σ : K.Sub Ω Δ) (η : M.Env Ω) where
    γ = M.sound (K._⟨_⟩ assignment σ) η

    sound : M.interpret (K._[_] target σ) η
    sound = M.sound (K._⟨_⟩ proof σ) η

    -- All substituted field values are read from actual source runs.
    commutes : Steps left-end γ (M.sound (K._⟨_⟩ lhs σ) η) ×
      Steps right-end γ (M.sound (K._⟨_⟩ rhs σ) η) ×
      Steps u γ (M.sound (K._⟨_⟩ argument σ) η)
    commutes = snd (field-of hl γ) , snd (field-of hr γ) , snd (field-of hz γ)

module Ordered = AtArm original
