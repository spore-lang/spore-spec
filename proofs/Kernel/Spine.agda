{-# OPTIONS --safe --without-K --two-level #-}

-- A transparent telescope is consumed left to right, irrespective of
-- the implicit/ordinary split. Each new argument lives over the previous
-- substitution. Neither the domains nor the result are restricted to sets.
module Kernel.Spine where

open import Syntax
open import Agda.Primitive using (SSetω)

-- Index the spine by the actual open definition and its fully
-- substituted body. The latter is computed by extending the environment,
-- not by applying the function.
data Spine {d} {Δ : Ctx d} : ∀ {g i j} {Γ : Ctx g} {A : Ty Γ i} {R : Ty Δ j} →
    Sub Δ Γ → Tm Γ A → Tm Δ R → SSetω where
  done : ∀ {σ : Sub Δ Γ} {b : Tm Γ A} → Spine σ b (b ⟨ σ ⟩)
  more : ∀ {σ : Sub Δ Γ} {b : Tm (Γ ▻ A) B} {R : Ty Δ j} {r : Tm Δ R} →
    (x : Tm Δ (A [ σ ])) → Spine (extend σ x) b r → Spine σ (lam b) r

apply : ∀ {Γ : Ctx g} {Δ : Ctx d} {A : Ty Γ i} {T : Ty Δ j}
    {σ : Sub Δ Γ} {f : Tm Γ A} {r : Tm Δ T} →
  Spine σ f r → Tm Δ (A [ σ ]) → Tm Δ T
apply done t = t
apply (more {σ = σ} x xs) t =
  apply xs (cast (extend-at σ x) (app (cast (sub-Π σ) t) x))

-- Keep conversion of the partially applied head in the induction
-- hypothesis. Ordinary beta, reindexing under a binder and application
-- congruence suffice, even if all later domains mention this argument.
reduce : ∀ {Γ : Ctx g} {Δ : Ctx d} {A : Ty Γ i} {T : Ty Δ j}
    {σ : Sub Δ Γ} {f : Tm Γ A} {r : Tm Δ T} →
  (s : Spine σ f r) → {t : Tm Δ (A [ σ ])} → t ≃ f ⟨ σ ⟩ → apply s t ≃ r
reduce done e = e
reduce (more {σ = σ} {b = b} x xs) e = reduce xs (then-eq
  (cast-cong (extend-at σ x) (then-eq
    (app-cong (then-eq (cast-cong (sub-Π σ) e) (sub-lam σ b)) x)
    (β-app (b ⟨ lift σ ⟩) x))) (sub-body σ b x))

call : ∀ {Γ : Ctx g} {Δ : Ctx d} {A : Ty Γ i} {T : Ty Δ j}
    {σ : Sub Δ Γ} {f : Tm Γ A} {r : Tm Δ T} →
  Spine σ f r → Tm Δ T
call {σ = σ} {f = f} s = apply s (f ⟨ σ ⟩)

beta : ∀ {Γ : Ctx g} {Δ : Ctx d} {A : Ty Γ i} {T : Ty Δ j}
    {σ : Sub Δ Γ} {f : Tm Γ A} {r : Tm Δ T} →
  (s : Spine σ f r) → call s ≃ r
beta s = reduce s equal

-- Reusable binders for an implicit type and for a proof about
-- the previously bound value.
parameter : Ty (Γ ▻ U i) i
parameter = El (cast (sub-U wk) top)

type-arg : (σ : Sub Δ Γ) → Ty Δ i → Tm Δ (U i [ σ ])
type-arg σ T = cast (rev (sub-U σ)) (code T)

instantiates : (σ : Sub Δ Γ) (T : Ty Δ i) → parameter [ extend σ (type-arg σ T) ] ≈ T
instantiates σ T = chain (lookup-extend σ (code T)) decode

indexed : (σ : Sub Δ Γ) (a : Tm Δ (A [ σ ])) →
  Id top top [ extend σ a ] ≈ Id a a
indexed σ a = chain (sub-Id (extend σ a))
  (chain (Id-cast (extend-wk σ a _)) (Id-cong (sub-top σ a) (sub-top σ a)))
