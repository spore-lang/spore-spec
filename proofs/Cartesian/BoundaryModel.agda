{-# OPTIONS --safe --without-K --two-level #-}

-- Realize checked clauses in the existing Extension semantics.
-- Type specialization is computational, so the only comparisons
-- used to align fibres are equalities of small residual terms.
module Cartesian.BoundaryModel where

open import Foundation
open import Cartesian.Faces using (Dim; Face; _+ᵈ_; merge; _·_; Holds; join; project)
open import Cartesian.Decision using (Decide; decided; holds?)
open import Cartesian.BoundaryTerms using (Heads; module Terms)
open import Cartesian.BoundaryRules using (module Source)
open import Cartesian.SideTerms using (module Syntax)
import Cartesian.Extension as E
import Cartesian.Projection as Projection

module Over {K T V i} (H : Heads K T) (dv : Decide V)
    (B : Syntax.Normal K V T → Set i)
    (read : (e : Terms.Expr H V) → B (Terms.tag H e)) where
  open Syntax K hiding (project)
  open Terms H

  into : ∀ {n} (e : Expr V) → tag e ≡ n → B n
  into e p = subst B p (read e)

  same : ∀ {n e d} → e ≡ d → (p : tag e ≡ n) (q : tag d ≡ n) → into e p ≡ into d q
  same {e = e} refl p q = cong (into e) (decided (compare dv) p q)

  -- The contacts built from residual equalities compose. The
  -- interpreted result type may have distinct higher paths.
  same-trans : ∀ {n e f g} (u : e ≡ f) (v : f ≡ g)
    (p : tag e ≡ n) (q : tag f ≡ n) (r : tag g ≡ n) →
    trans (same u p q) (same v q r) ≡ same (trans u v) p r
  same-trans {n} {e} refl refl p q r =
    trans (combine (d p q) (d q r))
      (cong (cong (into e)) (decided (λ x y → yes (d x y)) (trans (d p q) (d q r)) (d p r)))
    where
      d = decided (compare dv) {tag e} {n}
      combine : ∀ {x y z : tag e ≡ n} (u : x ≡ y) (v : y ≡ z) →
        trans (cong (into e) u) (cong (into e) v) ≡ cong (into e) (trans u v)
      combine refl refl = refl

  module Block {I Δ} (a : Source.TypeIndex H I Δ) {φ} (w : Source.Rows H I Δ φ)
               (ok : Source.AtType.Well H I Δ a w) where
    open Source H I Δ
    open AtType a using (Introduces; BodyChecks; checked-body; module Checked)
    open Checked w ok using (typed; common)

    family : E.Family Δ I V i
    family ρ σ = B (sub (merge σ ρ) a)

    clause : ∀ ρ σ → Holds φ σ → family ρ σ
    clause ρ σ p = into (replace (merge σ ρ) (side w σ p)) (typed ρ σ p)

    walls : E.Boundary ⊤ family
    walls = E.walls (λ _ → φ) (λ _ → clause)

    coherent : E.Coherent walls
    coherent _ _ ρ σ p q = same (common ρ σ p q) (typed ρ σ p) (typed ρ σ q)

    -- A source lambda and a computed normal form use the same
    -- construction, with the contacts supplied by their own checks.
    Checks = BodyChecks V w
    rebuild : ∀ b → Checks b → E.Ext walls
    rebuild b (t , c) = E.intro
      (λ ρ σ → into (replace (merge σ ρ) b) (t ρ σ))
      (λ _ ρ σ h → same (c ρ σ h) (t ρ σ) (typed ρ σ h))

    module Intro (b : Term) (good : Introduces w b) where
      derivation : Checks b
      derivation = checked-body w b good
      abstraction : E.Ext walls
      abstraction = rebuild b derivation
      body = E.apply abstraction
      fits = E.boundary abstraction tt

    module Evaluate (L : Set) (lookup : L → E.Ext walls) where
      -- Inputs are variables at the declared Extension type. A
      -- declaration of compatible walls need not have an inhabitant.
      module Project = Projection.Over H a w ok L
      open Project public using (Cube; variable₀; lam; alias; eta)
      open Project using (Form; Typed; whnf; head; typed-head; subject-reduction)

      meaning : Cube → E.Ext walls
      meaning (variable₀ x) = lookup x
      meaning (lam b good) = Intro.abstraction b good
      meaning (alias p) = meaning p
      meaning (eta p) = E.intro (λ ρ σ → E.apply (meaning p) ρ σ) (E.boundary (meaning p))

      η : ∀ p → meaning (eta p) ≡ meaning p
      η p = E.η (meaning p)

      -- Preserve the stored boundary when dropping the outward
      -- view. A complete application consults this boundary first.
      weak : Cube → E.Body family
      weak p = E.apply (meaning p)

      denote : ∀ ρ σ (t : Form V) → Typed ρ σ t → family ρ σ
      denote ρ σ (inl x) _ = E.apply (lookup x) ρ σ
      denote ρ σ (inr b) h = into b h

      reduce : Cube → E.Body family
      reduce p ρ σ = denote ρ σ (whnf p ρ σ) (subject-reduction p ρ σ)

      private
        fallback : ∀ p ρ σ → denote ρ σ (head p ρ σ) (typed-head p ρ σ) ≡ weak p ρ σ
        fallback (variable₀ _) _ _ = refl
        fallback (lam _ _) _ _ = refl
        fallback (alias p) ρ σ = fallback p ρ σ
        fallback (eta p) ρ σ = fallback p ρ σ

      equal-forms : ∀ ρ σ {t u} → t ≡ u → ∀ h k → denote ρ σ t h ≡ denote ρ σ u k
      equal-forms ρ σ {inl _} refl h k = refl
      equal-forms ρ σ {inr b} refl h k = same {e = b} refl h k

      sound : ∀ p ρ σ → reduce p ρ σ ≡ weak p ρ σ
      sound p ρ σ with holds? φ σ
      ... | yes h = sym (E.boundary (meaning p) tt ρ σ h)
      ... | no _ = fallback p ρ σ

      conversion : ∀ p q ρ σ → whnf p ρ σ ≡ whnf q ρ σ → weak p ρ σ ≡ weak q ρ σ
      conversion p q ρ σ e = trans (sym (sound p ρ σ)) (trans
        (equal-forms ρ σ e (subject-reduction p ρ σ) (subject-reduction q ρ σ)) (sound q ρ σ))

      β : ∀ b (good : Introduces w b) ρ σ → reduce (lam b good) ρ σ ≡ Intro.body b good ρ σ
      β b good = sound (lam b good)
      δ : ∀ p ρ σ → reduce (alias p) ρ σ ≡ reduce p ρ σ
      δ p ρ σ = trans (sound (alias p) ρ σ) (sym (sound p ρ σ))
      boundary : ∀ p ρ σ h → reduce p ρ σ ≡ clause ρ σ h
      boundary p ρ σ h = trans (sound p ρ σ) (E.boundary (meaning p) tt ρ σ h)

  -- Partial application projects the *formal* prefix out of
  -- the type, then uses the original view for full reduction.
  module Prefix {I X Δ} (θ : I → Dim Δ) (a : Source.TypeIndex H (I +ᵈ X) Δ)
      {φ} (w : Source.Rows H (I +ᵈ X) Δ φ) (ok : Source.AtType.Well H (I +ᵈ X) Δ a w)
      {L} (lookup : L → E.Ext (Block.walls a w ok)) where
    module Full = Block a w ok using (walls; clause; module Evaluate)
    open Full.Evaluate L lookup using (Cube; meaning; reduce; sound)
    module P = E.Prefix θ Full.walls using (partial; projected; residual; grouped; original)
    shape : E.face P.projected tt ≡ project φ
    shape = refl
    stored : Cube → E.Ext P.projected
    stored p = P.partial (meaning p)
    apply : Cube → E.Body P.residual
    apply p ρ σ = reduce p ρ (merge (ρ · θ) σ)

    grouped : ∀ p ρ σ → apply p ρ σ ≡ E.apply (stored p) ρ σ
    grouped p ρ σ = trans (sound p ρ (merge (ρ · θ) σ)) (sym (P.grouped (meaning p) ρ σ))

    original : ∀ p ρ σ h → apply p ρ σ ≡ Full.clause ρ (merge (ρ · θ) σ) h
    original p ρ σ h = trans (grouped p ρ σ) (P.original (meaning p) tt ρ σ h)
