{-# OPTIONS --safe --without-K --two-level #-}

-- Conversion of entire extensions, including higher boundary
-- witnesses. Rebuild contacts from one generic residual term.
-- No comparison of arbitrary proofs in the interpreted family.
module Cartesian.CanonicalExtension where

open import Foundation
open import Cartesian.Faces using (Dim; Holds; merge; var; free; bound; _+ᵈ_; const)
open import Cartesian.Decision using (Decide; decided; holds?)
open import Cartesian.BoundaryTerms using (Heads; module Terms)
open import Cartesian.BoundaryRules using (module Source)
open import Cartesian.SideTerms using (module Syntax)
import Cartesian.BoundaryModel as Model
import Cartesian.Extension as E
import Cartesian.Projection as Projection
open import PathRules using (Rules; module Derived)

module For (M : Rules) {K T V i} (H : Heads K T) (dv : Decide V)
    (B : Syntax.Normal K V T → Set i)
    (read : (e : Terms.Expr H V) → B (Terms.tag H e))
    {I Δ} (a : Source.TypeIndex H I Δ) {φ} (w : Source.Rows H I Δ φ)
    (ok : Source.AtType.Well H I Δ a w)
    {L} (lookup : L → E.Ext (Model.Over.Block.walls H dv B read a w ok)) where
  open Derived M using (funext)
  open Source H I Δ
  open AtType a using (Introduces; module Checked)
  open Checked w ok using (typed)
  open Terms H
  module N = Syntax K using (sub; compare; unit; resp)
  open Model.Over H dv B read using (into; same; module Block)
  open Block a w ok using (walls; family; module Intro; module Evaluate)
  open Evaluate L lookup using (meaning; weak; sound; conversion; equal-forms; module Project)
  open Project using (Cube; variable₀; lam; alias; eta; branch; fresh; ambient; formal;
                      whnf; subject-reduction; module Generic)

  -- The certificate lives entirely in residual syntax. At every
  -- valuation the names of *that* valuation have decidable equality.
  Checks : Term → Set
  Checks b = (∀ (ρ : Δ → Dim V) σ → tag (replace (merge σ ρ) b) ≡ N.sub (merge σ ρ) a) ×
             (∀ (ρ : Δ → Dim V) σ h → replace (merge σ ρ) b ≡ branch ρ σ h)
  checks-unique : ∀ b (p q : Checks b) → p ≡ q
  checks-unique b (t , c) (u , d) = cong₂ _,_
    (funext λ ρ → funext λ σ → decided (N.compare dv) (t ρ σ) (u ρ σ))
    (funext λ ρ → funext λ σ → funext λ h → decided (equal dv) (c ρ σ h) (d ρ σ h))

  rebuild : ∀ b → Checks b → E.Ext walls
  rebuild b (t , c) = E.intro
    (λ ρ σ → into (replace (merge σ ρ) b) (t ρ σ))
    (λ _ ρ σ h → same (c ρ σ h) (t ρ σ) (typed ρ σ h))

  private
    argument : ∀ {a b : Expr V} → _≡_ {A = Project.Form V} (inr a) (inr b) → a ≡ b
    argument {a} = cong (λ { (inl _) → a ; (inr t) → t })

  checks : ∀ p b → fresh p ≡ inr b → Checks b
  checks p b e = (λ ρ σ → subst (Project.Typed ρ σ) (sym (project ρ σ)) (subject-reduction p ρ σ)) ,
    (λ ρ σ h → argument (trans (project ρ σ) (Project.on-face p ρ σ h)))
    where project = Generic.applied (inr b) {V} p e

  -- On a neutral retain the actual environment, including the
  -- original higher contacts. A computed wall has no such input.
  interpret : ∀ p t → fresh p ≡ t → E.Ext walls
  interpret p (inl x) e = lookup x
  interpret p (inr b) e = rebuild b (checks p b e)

  canonical : Cube → E.Ext walls
  canonical p = interpret p (fresh p) refl

  independent : ∀ p q t e d → interpret p t e ≡ interpret q t d
  independent p q (inl x) e d = refl
  independent p q (inr b) e d = cong (rebuild b) (checks-unique b (checks p b e) (checks q b d))

  agree : ∀ p t d → canonical p ≡ interpret p t d
  agree p _ refl = refl

  converts : ∀ p q → fresh p ≡ fresh q → canonical p ≡ canonical q
  converts p q e = trans (agree p (fresh q) e) (independent p q (fresh q) e refl)

  private
    correctness : ∀ p t e ρ σ → E.apply (interpret p t e) ρ σ ≡ weak p ρ σ
    correctness p (inl x) e ρ σ = conversion (variable₀ x) p ρ σ (Generic.applied (inl x) p e ρ σ)
    correctness p (inr b) e ρ σ = trans
      (equal-forms ρ σ (Generic.applied (inr b) p e ρ σ)
        (fst (checks p b e) ρ σ) (subject-reduction p ρ σ)) (sound p ρ σ)

  computes : ∀ p ρ σ → E.apply (canonical p) ρ σ ≡ weak p ρ σ
  computes p = correctness p (fresh p) refl

  -- At fresh coordinates the eta expansion deliberately keeps
  -- the reference to the original projection. Delta is transparent.
  η : ∀ p → canonical (eta p) ≡ canonical p
  η p = converts (eta p) p (Project.η p ambient formal)
  δ : ∀ p → canonical (alias p) ≡ canonical p
  δ p = converts (alias p) p (Project.δ p ambient formal)

  β : ∀ b (good : Introduces w b) → canonical (lam b good) ≡ Intro.abstraction b good
  β b good = trans (agree (lam b good) (inr b) e)
    (cong (rebuild b) (checks-unique b (checks (lam b good) b e) derivation))
    where
      unit : ∀ t → replace (merge formal ambient) t ≡ t
      unit (f , x) = cong (f ,_) (trans
        (N.resp {ρ = var} (λ { (bound _) → refl ; (free _) → refl }) x) (N.unit x))
      e = trans (Project.β b good ambient formal) (cong inr (unit b))
      module All = Checked (more (entry {φ = const true} b) w) good using (typed; common)
      derivation : Checks b
      derivation = (λ ρ σ → All.typed ρ σ (inl tt)) , (λ ρ σ h → All.common ρ σ (inl tt) (inr h))

  -- If the generic point is not on a wall, even arbitrary
  -- environment entries are preserved with all their paths.
  open-shape : ¬ Holds φ formal → ∀ p → canonical p ≡ meaning p
  open-shape m (variable₀ x) = agree (variable₀ x) (inl x) e
    where
      e : fresh (variable₀ x) ≡ inl x
      e with holds? φ formal
      ... | yes h = abort (m h)
      ... | no _ = refl
  open-shape m (lam b good) = β b good
  open-shape m (alias p) = trans (δ p) (open-shape m p)
  open-shape m (eta p) = trans (η p) (open-shape m p)

-- Substitution into a source definition commutes with the full
-- interpretation, including on an everywhere-active boundary.
module Substitute (M : Rules) {K T V i} (H : Heads K T) (dv : Decide V)
    (B : Syntax.Normal K V T → Set i)
    (read : (e : Terms.Expr H V) → B (Terms.tag H e))
    {I Δ} (a : Source.TypeIndex H I Δ) {φ} (w : Source.Rows H I Δ φ)
    (ok : Source.AtType.Well H I Δ a w)
    {L N : Set} (θ : L → Projection.Over.Cube H a w ok N)
    (lookup : N → E.Ext (Model.Over.Block.walls H dv B read a w ok)) where
  open Projection.Substitute H a w ok θ using (apply; module P; module Q)
  module After = For M H dv B read a w ok lookup
  module Before = For M H dv B read a w ok (After.canonical ∘ θ)

  private
    variable-law : ∀ x → Dec (Holds φ P.formal) → Before.canonical (P.variable₀ x) ≡ After.canonical (θ x)
    variable-law x (no n) = Before.open-shape n (P.variable₀ x)
    variable-law x (yes h) = trans (Before.agree p (inr b) e)
      (trans (cong (After.rebuild b) (After.checks-unique b
        (Before.checks p b e) (After.checks (θ x) b d))) (sym (After.agree (θ x) (inr b) d)))
      where
        p = P.variable₀ x
        b = P.branch P.ambient P.formal h
        e = P.on-face p P.ambient P.formal h
        d = Q.on-face (θ x) Q.ambient Q.formal h

  sound : ∀ p → Before.canonical p ≡ After.canonical (apply p)
  sound (P.variable₀ x) = variable-law x (holds? φ P.formal)
  sound (P.lam b good) = trans (Before.β b good) (sym (After.β b good))
  sound (P.alias p) = trans (Before.δ p) (trans (sound p) (sym (After.δ (apply p))))
  sound (P.eta p) = trans (Before.η p) (trans (sound p) (sym (After.η (apply p))))
