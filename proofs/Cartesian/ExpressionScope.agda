{-# OPTIONS --safe --without-K --two-level #-}

-- Derive the caller's own telescope from its parameter expressions.
-- No compiler result or pre-normalized domain is an input.
module Cartesian.ExpressionScope where

open import Cartesian.Expression public
open import Agda.Primitive using (SSet)
open import Inference.Rule using (Rule; pure; known; _>>=_; equal; Valid; check)
  renaming (result to output)
import Inference.Decoration as D

data Parameters : SSet where
  done : Parameters
  bind-type : Parameters → Parameters
  bind : Expr → Parameters → Parameters

private
  -- First infer the codes in order. Looking in the final context
  -- would admit forward references in a domain.
  infer-prefix : List Code → Parameters → Rule (List Code)
  infer-prefix δ done = pure δ
  infer-prefix δ (bind-type ps) = infer-prefix (δ ++ type ∷ []) ps
  infer-prefix δ (bind e ps) = InScope.derive (canonical δ) e (expecting (hit type)) >>= λ u →
    infer-prefix (δ ++ value u ∷ []) ps

  snoc : ∀ {ν δ t} → Annotations ν δ → View ν t → Annotations ν (δ ++ t ∷ [])
  snoc D.[]ᵛ a = a D.∷ᵛ D.[]ᵛ
  snoc (v D.∷ᵛ vs) a = v D.∷ᵛ snoc vs a

  -- An Entry is indexed by its ambient classifier. Reconstruct it
  -- there while exposing only the prefix, retaining the chosen raw
  -- representative of every previous domain. Equality with the first
  -- pass is checked at each binder before it becomes available.
  decorate : Parameters → ∀ Γ {δ} → Annotations (types Γ) δ → ∀ ts →
    Rule (Annotations (types Γ) ts)
  decorate done Γ vs [] = pure D.[]ᵛ
  -- A small universe binder extends the scope without assuming Type
  -- is an inhabitant of itself. Its label is checked at the next level.
  decorate (bind-type ps) Γ vs (ref 0 ∷ ts) =
    let a = D.literal type
    in decorate ps Γ (snoc vs a) ts >>= λ rest → pure (a D.∷ᵛ rest)
  decorate (bind e ps) Γ vs (t ∷ ts) = WithPrefix.derive Γ vs e (expecting (hit type)) >>= λ u →
    equal codes (value u) t >>= λ q →
    let a = D.pin (cong hit q) (expression u)
    in decorate ps Γ (snoc vs a) ts >>= λ rest → pure (a D.∷ᵛ rest)
  decorate _ _ _ _ = known miss

module Header (ps : Parameters) where
  run = infer-prefix [] ps >>= λ Γ → decorate ps Γ D.[]ᵛ Γ >>= λ vs → pure (scope Γ vs)
  Proof = Valid run
  decision = check run
  proof : Witness (Context.accept decision) → Proof
  proof = extract (Context.accept decision)
  caller = output run ∘ proof

  impossible : Context.accept decision ≡ miss → ¬ Proof
  impossible = reject decision
    where
      reject : ∀ {A : Set} (d : Dec A) → Context.accept d ≡ miss → ¬ A
      reject (yes p) ()
      reject (no bad) _ = bad
