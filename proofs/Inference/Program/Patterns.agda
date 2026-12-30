{-# OPTIONS --safe --without-K #-}

-- One pattern derivation determines the mask used for coverage and
-- the ordered, graded telescope used for both typing and recursion.
module Inference.Program.Patterns where

open import Foundation
open import Inference.Program.Syntax
import Evidence.Matrix as M

Context = List (Ty × Grade)

proper : Grade → Grade
proper unknown = unknown
proper weak = strong
proper strong = strong

-- Only observations demanded by this matrix need to be exposed.
-- A list may have arbitrary length beyond the deepest test.
shape : ℕ → Ty → M.Shape
shape zero _ = M.leaf
shape (suc d) int = M.number
shape (suc d) bool = M.bit
shape (suc d) unit = M.leaf
shape (suc d) (a ⇒ b) = M.leaf
shape (suc d) (product a b) = M.pair (shape d a) (shape d b)
shape (suc d) (sum a b) = M.either (shape d a) (shape d b)
shape (suc d) (tree a i) = M.either (shape d a) (shape d (i ⇒ tree a i))
shape (suc d) (list a) = M.either M.leaf (M.pair (shape d a) (shape d (list a)))

Mask : ℕ → Ty → Set
Mask d a = M.Pattern (shape d a)

private
  variable
    d : ℕ
    a b : Ty
    g : Grade
    p q : Pattern
    Γ Δ : Context

data Fits : ∀ d a → Grade → Pattern → Context → Mask d a → Set where
  annotation : ∀ {l} → Fits d a g p Γ l → Fits d a g (annotated a p) Γ l
  ignore : ∀ {b} → Fits d a g (discard b) [] M.any
  capture : Fits d a g bind ((a , g) ∷ []) M.any
  numeral : ∀ {i} → Fits (suc d) int g (number i) [] (M.int i)
  truth : ∀ {c} → Fits (suc d) bool g (test c) [] (M.bool c)
  pair : ∀ {l r} → Fits d a (proper g) p Γ l → Fits d b (proper g) q Δ r →
    Fits (suc d) (product a b) g (fields tuple p q) (Γ ++ Δ) (M.both l r)
  in-left : ∀ {l} → Fits d a (proper g) p Γ l →
    Fits (suc d) (sum a b) g (tag left p) Γ (M.left l)
  in-right : ∀ {r} → Fits d b (proper g) p Γ r →
    Fits (suc d) (sum a b) g (tag right p) Γ (M.right r)
  leaf : ∀ {i l} → Fits d a (proper g) p Γ l →
    Fits (suc d) (tree a i) g (tag left p) Γ (M.left l)
  fork : ∀ {i l} → Fits d (i ⇒ tree a i) (proper g) p Γ l →
    Fits (suc d) (tree a i) g (tag right p) Γ (M.right l)
  stop : Fits (suc d) (list a) g empty [] (M.left M.any)
  cons : ∀ {l r} → Fits d a (proper g) p Γ l → Fits d (list a) (proper g) q Δ r →
    Fits (suc d) (list a) g (fields item p q) (Γ ++ Δ) (M.right (M.both l r))

fit : ∀ d a g p → Choice (Σ Context λ Γ → Σ (Mask d a) (Fits d a g p Γ))
fit d a g (annotated b p) =
  then-match (type-equal b a) λ { refl →
    then-match (fit d a g p) λ { (_ , _ , h) → hit (_ , _ , annotation h) } }
fit _ _ _ (discard _) = hit (_ , _ , ignore)
fit _ _ _ bind = hit (_ , _ , capture)
fit (suc d) int _ (number i) = hit (_ , _ , numeral)
fit (suc d) bool _ (test c) = hit (_ , _ , truth)
fit (suc d) (product a b) g (fields tuple p q) =
  then-match (fit d a (proper g) p) λ { (_ , _ , l) →
  then-match (fit d b (proper g) q) λ { (_ , _ , r) →
  hit (_ , _ , pair l r) } }
fit (suc d) (sum a b) g (tag left p) =
  then-match (fit d a (proper g) p) λ { (_ , _ , l) → hit (_ , _ , in-left l) }
fit (suc d) (sum a b) g (tag right p) =
  then-match (fit d b (proper g) p) λ { (_ , _ , r) → hit (_ , _ , in-right r) }
fit (suc d) (tree a i) g (tag left p) =
  then-match (fit d a (proper g) p) λ { (_ , _ , l) → hit (_ , _ , leaf l) }
fit (suc d) (tree a i) g (tag right p) =
  then-match (fit d (i ⇒ tree a i) (proper g) p) λ { (_ , _ , r) → hit (_ , _ , fork r) }
fit (suc d) (list a) _ empty = hit (_ , _ , stop)
fit (suc d) (list a) g (fields item p q) =
  then-match (fit d a (proper g) p) λ { (_ , _ , l) →
  then-match (fit d (list a) (proper g) q) λ { (_ , _ , r) →
  hit (_ , _ , cons l r) } }
fit _ _ _ _ = miss

open import Inference.Comparison using (maximum)

depth : Pattern → ℕ
depth (annotated _ p) = depth p
depth (discard _) = 0
depth bind = 0
depth (fields _ p q) = suc (maximum (depth p) (depth q))
depth (tag _ p) = suc (depth p)
depth _ = 1

module Scope {Name : Set} where
  open Language Name

  width : Rows → ℕ
  width end = 0
  width (arm p _ _ bs) = maximum (depth p) (width bs)

  origin : Context → Term → Grade
  origin Γ (var i) with at i Γ
  ... | hit (_ , g) = g
  ... | miss = unknown
  origin Γ (app f _) = proper (origin Γ f)
  origin Γ _ = unknown
