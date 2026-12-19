{-# OPTIONS --safe --without-K --two-level #-}

module Paths where

open import Syntax
open import Model using (Env; interpret; sound; substitute)
open import PathRules using (module Derived)
open import Agda.Builtin.Equality using (_≡_) renaming (refl to rfl)
import Agda.Builtin.Unit
open import Agda.Builtin.Sigma using (_,_)

unfolds : (R : PathRules.Rules) → {f h : Tm Γ (Π A B)}
          (p : Tm (Γ ▻ A) (Id (apply-top f) (apply-top h))) (ρ : Env Γ) →
          sound (funext R p) ρ ≡
          Derived.funext R {B = λ a → interpret B (ρ , a)} {sound f ρ} {sound h ρ}
                           (λ a → sound p (ρ , a))
unfolds R p ρ = rfl

-- Substitution cannot change the chosen rule or the computed endpoints.
reindex-path : {x y : Tm Γ A} (p : Tm Γ (Path R x y)) (σ : Sub Δ Γ) (ρ : Env Δ) →
               sound (cast (sub-Path σ) (p ⟨ σ ⟩)) ρ ≡ sound p (substitute σ ρ)
reindex-path p σ ρ = rfl

-- Conversion to Id gives a contradiction on the two natural literals.
distinct : Tm ε (Path R zero (suc zero)) → Model.⊥
distinct p with sound (path-to-id p) Agda.Builtin.Unit.tt
... | ()
