{-# OPTIONS --safe --without-K #-}

-- The inverse direction of a pattern substitution. Only a discarded
-- position needs an old projection. Names consume the actual telescope,
-- and literals and constructors are supplied by the pattern itself.
open import Inference.Program.Syntax

module Inference.Program.Refinement (Name : Set) where

open import Foundation
open Language Name
open import Inference.Program.Match Name using (module Change; probe; found)

private
  _>>=_ = then-match
  variable
    p q : Pattern
    x y : Value
    xs ys us vs : Env

-- The two unused suffixes matter. The next field may have exactly the
-- same type, and the outer scope may shadow a spelling from the pattern.
restore : Pattern → Env → Env → Choice (Value × Env × Env)
restore (annotated _ p) xs us = restore p xs us
restore (discard _) xs [] = miss
restore (discard _) xs (x ∷ us) = hit (x , xs , us)
restore bind [] us = miss
restore bind (x ∷ xs) us = hit (x , xs , us)
restore (number i) xs us = hit (lit i , xs , us)
restore (test b) xs us = hit (flag b , xs , us)
restore empty xs us = hit (none , xs , us)
restore (tag c p) xs us = do
  x , ys , vs ← restore p xs us
  hit (wrap c x , ys , vs)
restore (ordered o c p q) xs us = do
  x , ys , vs ← restore p xs us
  y , zs , ws ← restore q ys vs
  hit (arrange o (pack c) x y , zs , ws)

Restores : Pattern → Value → Env → Env → Set
Restores p x xs us = ∀ ρ δ → restore p (xs ++ ρ) (us ++ δ) ≡ hit (x , ρ , δ)

record Equation (p : Pattern) (x : Value) (xs : Env) : Set where
  constructor proved
  field
    projections : Env
    original : Restores p x xs projections
    later : ∀ σ → Restores p (Change.val σ x) (Change.env σ xs) (Change.env σ projections)

  -- Machine.branch pushes all the captures in front of the caller.
  -- Retesting after substitution yields precisely that prefix, and
  -- reconstructing the subject leaves the substituted caller intact.
  enter : ∀ σ ρ → probe p x ≡ found xs →
    (probe p (Change.val σ x) ≡ found (Change.env σ xs)) ×
    (restore p (Change.env σ (xs ++ ρ)) (Change.env σ projections) ≡
      hit (Change.val σ x , Change.env σ ρ , []))
  enter σ ρ success rewrite Change.append σ xs ρ =
    subst (λ r → Change.Stable σ r (probe p (Change.val σ x))) success (Change.stable σ p x) ,
    trans (cong (restore p (Change.env σ xs ++ Change.env σ ρ))
      (sym (++-unit (Change.env σ projections)))) (later σ (Change.env σ ρ) [])
open Equation

ignored : ∀ {b} → Equation (discard b) x []
ignored {x = x} = proved (x ∷ []) (λ _ _ → refl) (λ _ _ _ → refl)

bound : Equation bind x (x ∷ [])
bound = proved [] (λ _ _ → refl) (λ _ _ _ → refl)

integer-test : ∀ {i} → Equation (number i) (lit i) []
integer-test = proved [] (λ _ _ → refl) (λ _ _ _ → refl)

boolean-test : ∀ {b} → Equation (test b) (flag b) []
boolean-test = proved [] (λ _ _ → refl) (λ _ _ _ → refl)

nil-test : Equation empty none []
nil-test = proved [] (λ _ _ → refl) (λ _ _ _ → refl)

annotate : ∀ {a} → Equation p x xs → Equation (annotated a p) x xs
annotate (proved us h k) = proved us h k

wrap′ : ∀ {c} → Equation p x xs → Equation (tag c p) (wrap c x) xs
projections (wrap′ h) = projections h
original (wrap′ h) ρ δ rewrite original h ρ δ = refl
later (wrap′ h) σ ρ δ rewrite later h σ ρ δ = refl

private
  distribute : ∀ o c σ x y →
    arrange o (pack c) (Change.val σ x) (Change.val σ y) ≡ Change.val σ (arrange o (pack c) x y)
  distribute direct-order _ _ _ _ = refl
  distribute reverse-order _ _ _ _ = refl

pack′ : ∀ {c x xs y ys} o → Equation p x xs → Equation q y ys →
  Equation (ordered o c p q) (arrange o (pack c) x y) (xs ++ ys)
projections (pack′ o h k) = projections h ++ projections k
original (pack′ {xs = xs} {ys = ys} o h k) ρ δ
  rewrite ++-assoc xs ys ρ | ++-assoc (projections h) (projections k) δ
        | original h (ys ++ ρ) (projections k ++ δ) | original k ρ δ = refl
later (pack′ {c = c} {x = x} {xs = xs} {y = y} {ys = ys} o h k) σ ρ δ
  rewrite Change.append σ xs ys | Change.append σ (projections h) (projections k)
        | ++-assoc (Change.env σ xs) (Change.env σ ys) ρ
        | ++-assoc (Change.env σ (projections h)) (Change.env σ (projections k)) δ
        | later h σ (Change.env σ ys ++ ρ) (Change.env σ (projections k) ++ δ)
        | later k σ ρ δ | distribute o c σ x y = refl
