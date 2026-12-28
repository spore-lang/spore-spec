{-# OPTIONS --safe --without-K --two-level #-}

-- Combine the two substitution laws at the actual result index.
-- The two checks can select different clauses. No equality of
-- inhabitants of the result type is assumed.
open import Foundation hiding (At)
open import Cartesian.Decision using (Decide)

module Cartesian.CallKernel {Name : Set} (names : Decide Name) where

import Syntax as K
import Model as M
open import Inference.Telescope names using (Program; signature)
open import Kernel.Elaboration names using (module InContext)
open import Cartesian.CallClauses names
open import Cartesian.Faces using (Dim; Face; _+ᵈ_; bound; _·_; Holds)

private
  variable
    k : Level
    Θ : K.Ctx k
    V W : Set

module ForCall {d j g i} {Δ : K.Ctx d} {Γ : K.Ctx g} {A : K.Ty Γ i}
    (infer : Code → Choice Code) (decode : Code → M.Env Δ → Set j)
    (src : Program) {σ : K.Sub Δ Γ} {b : K.Tm Γ A}
    (impl : InContext.Implements infer decode src σ b)
    {P} (dp : Decide P) (ends : P → Bool → Code) (a : Arguments) where
  private module F = For dp ends infer (signature src) a using (Checks; Expected; module Wall; module Change)
  open InContext infer decode
  private module G = Given src impl using (check; agrees)

  compile : ∀ {n : F.Expected V} (d : F.Checks n) → Compiled σ b (fst d)
  compile d = G.check a (fst d) (fst (snd d))

  module At {n : F.Expected V} (d : F.Checks n) (τ : K.Sub Θ Δ) (γ : M.Env Θ) where
    open Compiled (compile d)
    transport = cast (cong (λ T → T (M.substitute τ γ)) represents)
    initial final : decode (fst d) (M.substitute τ γ)
    initial = transport (M.sound (K._⟨_⟩ term τ) γ)
    final = transport (M.sound (K._⟨_⟩ reduced τ) γ)
    computes : initial ≡ final
    computes = cong transport (preserves τ γ)

  -- Keep the specified index path. This also applies to a fresh
  -- derivation after a change of the formal dimension context.
  compare : ∀ {n : F.Expected V} {m : F.Expected W} (d : F.Checks n) (d′ : F.Checks m)
    (e : fst d ≡ fst d′) (τ : K.Sub Θ Δ) (γ : M.Env Θ) →
    subst (λ t → decode t (M.substitute τ γ)) e (At.initial d τ γ) ≡ At.final d′ τ γ
  compare d d′ e τ γ = trans
    (G.agrees a e (fst (snd d)) (fst (snd d′)) (M.substitute τ γ)) (At.computes d′ τ γ)

  module Wall {I X} (di : Decide I) (n : F.Expected (I +ᵈ X)) (φ : Face I)
      (ok : let open F.Wall di n φ in Pass verdict) where
    open F.Wall.Given di n φ ok using (derive; consistent; rows)
    typed : ∀ (α : I +ᵈ X → Dim V) (h : Holds φ (α ∘ bound)) → Compiled σ b (fst (derive α h))
    typed α h = compile (derive α h)

    module Point (α : I +ᵈ X → Dim V) (h : Holds φ (α ∘ bound)) where
      open Compiled (typed α h) public using (term; preserves; reduces)

    stable : ∀ (α : I +ᵈ X → Dim V) (β : V → Dim W) h k (τ : K.Sub Θ Δ) (γ : M.Env Θ) →
      subst (λ t → decode t (M.substitute τ γ)) (consistent α β h k)
        (At.initial (derive α h) τ γ) ≡ At.final (derive (β · α) k) τ γ
    stable α β h k = compare (derive α h) (derive (β · α) k) (consistent α β h k)

    -- Fresh checking may change the number and order of live clauses.
    -- Compare at a point of the new guard, not by zipping the two tables.
    module Recheck {J Y} (dj : Decide J) (δ : I → Dim J) (ρ : X → Dim (J +ᵈ Y)) where
      private
        module C = F.Change di dj n φ δ ρ using (θ; ψ; module From; module After)
        module R = C.From rows
      open R using (module Fresh; sufficient; necessary; rechecked) public

      module Accepted (ok′ : Fresh.Pass Fresh.result) where
        fresh = fst (Fresh.accept Fresh.result ok′)
        now = C.After.sound C.ψ fresh

        index : ∀ (α : J +ᵈ Y → Dim V) h k → fst (R.before (α · C.θ) k) ≡ fst (now α h)
        index α h k = sym (cong fst (R.agrees fresh α h k))

        commutes : ∀ (α : J +ᵈ Y → Dim V) h k (τ : K.Sub Θ Δ) (γ : M.Env Θ) →
          subst (λ t → decode t (M.substitute τ γ)) (index α h k)
            (At.initial (R.before (α · C.θ) k) τ γ) ≡ At.final (now α h) τ γ
        commutes α h k = compare (R.before (α · C.θ) k) (now α h) (index α h k)
