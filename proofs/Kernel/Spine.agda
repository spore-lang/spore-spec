{-# OPTIONS --safe --without-K --two-level #-}

-- A transparent telescope is consumed left to right, irrespective of
-- the implicit/ordinary split. Each new argument lives over the previous
-- substitution. Neither the domains nor the result are restricted to sets.
module Kernel.Spine where

open import Syntax
import Foundation as F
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

-- An unreduced child and its derivation at the exact operand type.
-- The index is the normal argument used to check subsequent binders.
record Expansion {g i} {Γ : Ctx g} {A : Ty Γ i} (x : Tm Γ A) : SSetω where
  constructor expands
  field
    expression : Tm Γ A
    contracts : expression ≃ x
open Expansion public

-- An implicit type input can also contain calls, for instance in
-- the endpoints of an identity. Keep it before conversion to a code.
record TypeExpansion {g i} {Γ : Ctx g} (A : Ty Γ i) : SSetω where
  constructor expands-type
  field
    formation : Ty Γ i
    converts : formation ≈ A

  as-code : Expansion (code A)
  as-code = expands (code formation) (code-cong converts)

fixed-type : TypeExpansion A
fixed-type {A = A} = expands-type A same

fixed : {x : Tm Γ A} → Expansion x
fixed {x = x} = expands x equal

convert : {D : Ty Γ i} (p : A ≈ D) {x : Tm Γ A} → Expansion x → Expansion (cast p x)
convert p (expands t h) = expands (cast p t) (cast-cong p h)

move : (d : (x y : X) → F.Dec (x F.≡ y)) {C : X → Ty Γ i}
  (t : (x : X) → Tm Γ (C x)) {x y : X} → x F.≡ y → Expansion (t x) → Expansion (t y)
move d {C} t e (expands x p) = expands (cast (at-key d C e) x)
  (then-eq (cast-cong (at-key d C e) p) (at-entry d t e))

argument : {f : Tm Γ (Π A B)} {x : Tm Γ A} →
  Expansion f → Expansion x → Expansion (app f x)
argument {B = B} {x = x} (expands g p) (expands y e) =
  expands (cast (inst B e) (app g y)) (then-eq (argument-cong g e) (app-cong p x))

-- One expansion per binder, including the implicit prefix. The
-- original spine, its fully dependent substitution and beta proof
-- stay the same even when several children return the same local.
data Inputs {d} {Δ : Ctx d} : ∀ {g i j} {Γ : Ctx g} {A : Ty Γ i} {R : Ty Δ j}
    {σ : Sub Δ Γ} {f : Tm Γ A} {r : Tm Δ R} → Spine σ f r → SSetω where
  finish : ∀ {σ : Sub Δ Γ} {b : Tm Γ A} → Inputs (done {σ = σ} {b = b})
  push : ∀ {σ : Sub Δ Γ} {b : Tm (Γ ▻ A) B} {R : Ty Δ j} {r : Tm Δ R}
      {x : Tm Δ (A [ σ ])} {s : Spine (extend σ x) b r} →
    Expansion x → Inputs s → Inputs (more x s)

expand : ∀ {σ : Sub Δ Γ} {f : Tm Γ A} {R : Ty Δ j} {r : Tm Δ R}
    {s : Spine σ f r} {t : Tm Δ (A [ σ ])} → Inputs s → Expansion t → Expansion (apply s t)
expand finish t = t
expand {σ = σ} (push {x = x} a as) t =
  expand as (convert (extend-at σ x) (argument (convert (sub-Π σ) t) a))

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
