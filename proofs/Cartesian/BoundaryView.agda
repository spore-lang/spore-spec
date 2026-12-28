{-# OPTIONS --safe --without-K --two-level #-}

-- Retyping a projected value may forget a wall or check a new one
-- by eta expansion. Equality of the two types still requires actual
-- face entailment in both directions.
module Cartesian.BoundaryView where

open import Foundation hiding (map)
open import Cartesian.Faces using (Dim; end; Holds; const; merge; _+ᵈ_; _·_)
open import Cartesian.Decision using (Decide; decided; holds?)
open import Cartesian.SideTerms using (module Syntax)
open import Cartesian.BoundaryTerms using (Heads; module Terms)
open import Cartesian.BoundaryRules using (module Source)
import Cartesian.Cover as Cover
import Cartesian.Checking as Checking
import Cartesian.Extension as E
import Cartesian.Projection as Projection
open import PathRules using (Rules; module Derived)
import Cartesian.BoundaryModel as Model

module View {K T} (H : Heads K T) {I Δ} (a : Source.TypeIndex H I Δ) {φ ψ}
    (src : Source.Rows H I Δ φ) (tgt : Source.Rows H I Δ ψ)
    (good : Source.AtType.Well H I Δ a src) (valid : Source.AtType.Well H I Δ a tgt)
    (di : Decide I) (dΔ : Decide Δ) where
  open Syntax K using (sub)
  open Source H I Δ
  open AtType a
  open Terms H using (tag; Expr; replace)
  module C = Cover I di using (Entails; decide)

  -- The formal parameters are aligned by binding the same I.
  -- The common index a is already in residual form.
  Joint = Well (more src tgt)
  Includes = C.Entails ψ φ × Joint
  SameType = C.Entails φ ψ × Includes

  -- A known body can satisfy more than its declared shape.
  module Candidate (L : Set) where
    module P = Projection.Over H a src good L
    open P using (Cube; variable₀; lam; alias; eta)
    Agrees : Cube → Set₁
    Agrees p = P.Against.Agrees di dΔ p tgt

    Fits : Cube → Set₁
    Fits (variable₀ _) = Includes
    Fits (lam b _) = Introduces tgt b
    Fits (alias p) = Fits p
    Fits (eta p) = Fits p

    -- Keep the original view on At. A boundary absent from the
    -- target still computes, and a new target face must also hold.
    matches : ∀ p → Fits p → Agrees p
    matches (variable₀ x) (entails , agree) ρ σ h =
      trans (P.on-face (variable₀ x) ρ σ (entails σ h))
        (cong inr (Checked.common (more src tgt) agree ρ σ (inl (entails σ h)) (inr h)))
    matches (lam b ok) intro ρ σ h = trans (P.β b ok ρ σ)
      (cong inr (Checked.common (more (entry {φ = const true} b) tgt) intro ρ σ (inl tt) (inr h)))
    matches (alias p) e ρ σ h = trans (P.δ p ρ σ) (matches p e ρ σ h)
    matches (eta p) e ρ σ h = trans (P.η p ρ σ) (matches p e ρ σ h)

    -- A failed test really has a missing or mismatched target
    -- boundary within this residual language.
    private
      argument : ∀ {V} {b c : Expr V} → _≡_ {A = P.Form V} (inr b) (inr c) → b ≡ c
      argument {b = b} = cong (λ { (inl _) → b ; (inr t) → t })
      covered : ∀ x → Agrees (variable₀ x) → C.Entails ψ φ
      covered x h σ q with holds? φ σ | h (λ _ → end false) σ q
      ... | yes r | _ = r
      ... | no _ | ()

    complete : ∀ p → Agrees p → Fits p
    complete (variable₀ x) h = covered x h , joint {c = src} {tgt} good valid
      (λ ρ σ p q → argument (trans (sym (P.on-face (variable₀ x) ρ σ p)) (h ρ σ q)))
    complete (lam b ok) h = joint {c = entry {φ = const true} b} {tgt}
      (λ α p q → ok α (inl p) (inl q)) valid
      (λ ρ σ _ q → argument (trans (sym (P.β b ok ρ σ)) (h ρ σ q)))
    complete (alias p) h = complete p (λ ρ σ q → trans (sym (P.δ p ρ σ)) (h ρ σ q))
    complete (eta p) h = complete p (λ ρ σ q → trans (sym (P.η p ρ σ)) (h ρ σ q))

    check : ∀ p → Dec (Fits p)
    check p with P.Against.verify di dΔ p tgt
    ... | inl e = yes (complete p e)
    ... | inr n = no λ h → P.Against.reject di dΔ p tgt n (matches p h)

  -- Checking a fresh neutral also demands real source coverage.
  -- The common-wall comparison is symmetric, so the reverse test
  -- only needs the other direction of entailment.
  includes? : Dec Includes
  includes? = Candidate.check ⊤ (Projection.Over.variable₀ tt)

  same? : Dec SameType
  same? with C.decide φ ψ
  ... | inr (σ , p , m) = no λ h → m (fst h σ p)
  ... | inl h with includes?
  ...   | yes k = yes (h , k)
  ...   | no n = no λ h → n (snd h)

  -- Fibre conversion is applied to the projected value, including
  -- every old boundary term. Read the target declaration in that
  -- same converted language. No semantic overlap premise is needed.
  module Map {V i j} (dv : Decide V) (B : Syntax.Normal K V T → Set i)
      (D : Syntax.Normal K V T → Set j) (coerce : ∀ n → B n → D n)
      (read : (t : Expr V) → B (tag t)) where
    module S = Model.Over H dv B read using (into; module Block)
    module R = Model.Over H dv D (λ t → coerce (tag t) (read t)) using (into; same; module Block)
    module Old = S.Block a src good using (walls; clause; family; module Evaluate)
    module New = R.Block a tgt valid using (walls; clause; family; module Evaluate)
    module Input = Checked src good using (typed)
    module Output = Checked tgt valid using (typed)
    map : ∀ ρ σ → Old.family ρ σ → New.family ρ σ
    map ρ σ = coerce (sub (merge σ ρ) a)
    module Change = Checking.Change Old.walls New.walls map

    private
      transfer : ∀ t {n} (p : tag t ≡ n) → coerce n (S.into t p) ≡ R.into t p
      transfer t refl = refl

    uniform : Includes → (z : E.Ext Old.walls) → E.Ext New.walls
    uniform (cover , joint) z = Change.check z (Change.uniform covers common z)
      where
        covers : Checking.Covers (E.face Old.walls) (E.face New.walls)
        covers _ σ p = tt , cover σ p
        common : Change.Common
        common _ _ ρ σ p q = trans (transfer (replace (merge σ ρ) (side src σ p)) (Input.typed ρ σ p))
          (R.same (Checked.common (more src tgt) joint ρ σ (inl p) (inr q))
            (Input.typed ρ σ p) (Output.typed ρ σ q))

    module Apply {L} (lookup : L → E.Ext Old.walls) where
      open Candidate L using (Fits; matches; module P)
      open Old.Evaluate L lookup using (Cube; meaning; sound; equal-forms; reduce)
      private
        at-target : ∀ p → Fits p → ∀ ρ σ h → map ρ σ (reduce p ρ σ) ≡ New.clause ρ σ h
        at-target p e ρ σ h = trans
          (cong (map ρ σ) (equal-forms ρ σ (matches p e ρ σ h)
            (P.subject-reduction p ρ σ) (Output.typed ρ σ h)))
          (transfer (replace (merge σ ρ) (side tgt σ h)) (Output.typed ρ σ h))

      fits : ∀ p → Fits p → Change.Fits (meaning p)
      fits p e _ ρ σ h = trans (cong (map ρ σ) (sym (sound p ρ σ))) (at-target p e ρ σ h)

      adapt : ∀ p → Fits p → E.Ext New.walls
      adapt p e = Change.check (meaning p) (fits p e)
      computes : ∀ p e ρ σ → E.apply (adapt p e) ρ σ ≡ map ρ σ (reduce p ρ σ)
      computes p e ρ σ = cong (map ρ σ) (sym (sound p ρ σ))

      -- The stored view and the weakened view expose the same At
      -- at every coordinate when the fibre action is identity.
      old-face : ∀ p e ρ σ h → E.apply (adapt p e) ρ σ ≡ map ρ σ (Old.clause ρ σ h)
      old-face p e ρ σ h = cong (map ρ σ) (E.boundary (meaning p) tt ρ σ h)

      -- Two neutral At nodes are compared without their stored
      -- views. This is sound for a shared environment retyped by
      -- uniform. Later substitution can expose a wall on only one
      -- side, so syntactic equality of the resumed forms is too strong.
      module Retype (inc : Includes) where
        module Left = Old.Evaluate L lookup
        module Right = New.Evaluate L (uniform inc ∘ lookup)
        module Q = Right.Project

        module After {X} (ρ : Δ → Dim X) (σ : I → Dim X) (τ : X → Dim V) where
          ρ′ = τ · ρ
          σ′ = τ · σ
          module First = P.Later τ ρ σ
          module Second = Q.Later τ ρ σ
          private
            common : ∀ t h k → map ρ′ σ′ (Left.denote ρ′ σ′ (First.resume t) h) ≡
              Right.denote ρ′ σ′ (Second.resume t) k
            common (inl x) h k = trans (cong (map ρ′ σ′) l) (sym r)
              where
                l = trans (Left.equal-forms ρ′ σ′ {t = P.whnf (P.variable₀ x) ρ′ σ′} refl h
                  (P.subject-reduction (P.variable₀ x) ρ′ σ′)) (Left.sound (P.variable₀ x) ρ′ σ′)
                r = trans (Right.equal-forms ρ′ σ′ {t = Q.whnf (Q.variable₀ x) ρ′ σ′} refl k
                  (Q.subject-reduction (Q.variable₀ x) ρ′ σ′)) (Right.sound (Q.variable₀ x) ρ′ σ′)
            common (inr b) h k = trans (transfer (replace τ b) h)
              (R.same {e = replace τ b} refl h k)

            compare : ∀ t {b c} → b ≡ First.resume t → c ≡ Second.resume t →
              ∀ h k → map ρ′ σ′ (Left.denote ρ′ σ′ b h) ≡ Right.denote ρ′ σ′ c k
            compare t refl refl = common t

          sound-at : ∀ p q → P.whnf p ρ σ ≡ Q.whnf q ρ σ →
            map ρ′ σ′ (Left.reduce p ρ′ σ′) ≡ Right.reduce q ρ′ σ′
          sound-at p q e = compare (Q.whnf q ρ σ)
            (trans (sym (First.stable p)) (cong First.resume e)) (sym (Second.stable q))
            (P.subject-reduction p ρ′ σ′) (Q.subject-reduction q ρ′ σ′)

  -- equal_at also has a type-directed Unit rule. Even a neutral
  -- value then fits every target. The shape test is unchanged.
  module UnitAt (M : Rules) {V} (dv : Decide V) where
    open Derived M using (funext)
    module Unit = Model.Over H dv (λ _ → ⊤) (λ _ → tt)
    module Old = Unit.Block a src good using (walls)
    module New = Unit.Block a tgt valid using (walls)
    module Change = Checking.Change Old.walls New.walls (λ _ _ → id)
    adapt : E.Ext Old.walls → E.Ext New.walls
    adapt z = Change.check z (λ _ _ _ _ → refl)

    -- Equality of the contacts here uses decidability of Unit
    -- only. In a universe this very step would be invalid.
    unique : (x y : E.Ext New.walls) → x ≡ y
    unique x y = cong (E.intro {w = New.walls} (E.apply x))
      (funext λ k → funext λ ρ → funext λ σ → funext λ h →
        decided {Z = ⊤} (λ _ _ → yes refl) (E.boundary x k ρ σ h) (E.boundary y k ρ σ h))

    Shape = C.Entails φ ψ × C.Entails ψ φ
    shape? : Dec Shape
    shape? with C.decide φ ψ | C.decide ψ φ
    ... | inl f | inl g = yes (f , g)
    ... | inr (σ , p , n) | _ = no λ h → n (fst h σ p)
    ... | _ | inr (σ , p , n) = no λ h → n (snd h σ p)
