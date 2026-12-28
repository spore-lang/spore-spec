{-# OPTIONS --safe --without-K #-}

-- The boundary_cases obligation of a projected type. Specialize
-- the *actual* coordinates, then check the whole remaining use of
-- the projected expression, not its unspecialized head.
module Cartesian.Reachable where

open import Foundation
open import Cartesian.Faces using (Dim; var; end; act; _·_; surface; Holds; restrict-in; restrict-out)
open import Cartesian.Decision using (Decide)
open import Cartesian.Uniform using (world; World; Names; env; _⇒_; ren; at-source)
open import Cartesian.FaceCases using (Stable; module Names)
open import Cartesian.BoundaryTerms using (Heads; module Terms)
open import Cartesian.BoundaryRules using (module Source)
open import Cartesian.Projection using (module Over)

module Actual {K T X} (H : Heads K T) {I Δ} (a : Source.TypeIndex H I Δ)
    {φ} (c : Source.Rows H I Δ φ) (good : Source.AtType.Well H I Δ a c)
    {L} (p : Over.Cube H a c good L) (ρ : Δ → Dim X) (θ : I → Dim X) where
  open Terms H using (Expr; replace)
  open Over H a c good L using (whnf; Form; module Move)

  project : (w : World X) → Form (Names w)
  project w = whnf p (env w · ρ) (env w · θ)

  -- The continuation may describe further projections, or an
  -- ordinary application. Its test must survive actual substitution
  -- on already exposed terms. Nothing is assumed of neutral At.
  module Check (test : (w : World X) → Expr (Names w) → Set)
      (preserve : ∀ {w v} (f : w ⇒ v) t → test w t → test v (replace (ren f) t)) where
    Verdict : (w : World X) → Form (Names w) → Set
    Verdict w (inl _) = ⊥
    Verdict w (inr t) = test w t

    Goal : World X → Set
    Goal w = Verdict w (project w)

    stable : Stable Goal
    stable {w} {v} f h = subst (Verdict v) (Step.stable p) (next (project w) h)
      where
        module Step = Move (ren f) (env w · ρ) (env w · θ) (env v · ρ) (env v · θ)
          (λ x → at-source f (ρ x)) (λ i → at-source f (θ i))
        next : ∀ b → Verdict w b → Verdict v (Step.resume b)
        next (inl _) ()
        next (inr t) = preserve f t

    module Inspect (dx : Decide X) (dec : ∀ σ t → Dec (test (world X σ) t)) where
      module Search = Names.Under dx (surface (act θ φ)) Goal stable
      Valid = ∀ w → Holds φ (env w · θ) → Goal w
      Failure = Σ (X → Dim X) λ σ → Holds φ (σ · θ) × (¬ Goal (world X σ))

      private
        check : ∀ σ → Dec (Goal (world X σ))
        check σ with project (world X σ)
        ... | inl _ = no id
        ... | inr t = dec σ t

      decide : Valid ⊎ Failure
      decide with Search.verify check
      ... | inl ok = inl λ w h → ok w (restrict-in φ θ (env w) h)
      ... | inr (σ , h , n) = inr (σ , restrict-out φ θ σ h , n)
