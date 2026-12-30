{-# OPTIONS --safe --without-K #-}

-- One pattern derivation determines the mask used for coverage and
-- the ordered, graded telescope used for both typing and recursion.
module Inference.Program.Patterns where

open import Foundation
open import Inference.Program.Syntax
import Evidence.Matrix as M
import Inference.Program.Fields as F

-- An untracked expression carries no size claim. A tracked one
-- remembers the precise slot of the surrounding definition.
data Origin : Set where
  free : Origin
  input-at under-input : ℕ → Origin
  from-fields : Origin → Origin → Origin

Context = List (Ty × Origin)

parameters : (ℕ → ℕ) → List Ty → Context → Context
parameters next [] Γ = Γ
parameters next (a ∷ as) Γ = parameters (next ∘ suc) as ((a , input-at (next 0)) ∷ Γ)

-- Packing a value and immediately projecting it does not make it
-- smaller. A unary constructor uses the first slot. A callback result
-- has no field origin of its own in this representation.
data Projection : Set where
  first-slot second-slot applied : Projection

project : Origin → Projection → Origin
project free _ = free
project (input-at i) _ = under-input i
project (under-input i) _ = under-input i
project (from-fields l r) first-slot = l
project (from-fields l r) second-slot = r
project (from-fields _ _) applied = free

-- Only observations demanded by this matrix need to be exposed.
-- A list may have arbitrary length beyond the deepest test.
shape : ℕ → Ty → M.Shape
shape zero _ = M.leaf
shape (suc d) int = M.number
shape (suc d) bool = M.bit
shape (suc d) unit = M.leaf
shape (suc d) (a ⇒ b) = M.leaf
shape (suc d) (product a b) = M.pair (shape (suc d) a) (shape (suc d) b)
shape (suc d) (sum a b) = M.either (shape d a) (shape d b)
shape (suc d) (tree a i) = M.either (shape d a) (shape d (i ⇒ tree a i))
shape (suc d) (list a) = M.either M.leaf (M.pair (shape d a) (shape d (list a)))

Mask : ℕ → Ty → Set
Mask d a = M.Pattern (shape d a)

private
  variable
    d : ℕ
    a b : Ty
    g : Origin
    p q : Pattern
    Γ Δ : Context

-- Column selection is a structural operation. A synthetic remainder
-- keeps the original provenance of each field and earns no descent.
selected rest-of : FieldOrder → Origin → Origin → Origin
selected direct-order x y = x
selected reverse-order x y = y
selected (further o) x y = selected o (project y first-slot) (project y second-slot)
rest-of direct-order x y = y
rest-of reverse-order x y = x
rest-of (further o) x y = from-fields x (rest-of o (project y first-slot) (project y second-slot))

take-field leave-fields : FieldOrder → Origin → Origin
take-field o g = selected o (project g first-slot) (project g second-slot)
leave-fields o g = rest-of o (project g first-slot) (project g second-slot)

-- Keep masks in their original columns, even when a test moved across
-- several fields. Only recursive structure needs a depth cutoff.
unzip : ∀ {s t} → M.Pattern (M.pair s t) → M.Pattern s × M.Pattern t
unzip M.any = M.any , M.any
unzip (M.both l r) = l , r

columns : ∀ d {o a b u v} → F.Plan o a b u v → Mask d u → Mask d v →
  M.Pattern (M.pair (shape d a) (shape d b))
columns d F.lead l r = M.both l r
columns d F.trail l r = M.both r l
columns zero (F.enter s) M.any M.any = M.both M.any M.any
columns (suc d) (F.enter s) l r =
  M.both (fst (unzip r)) (columns (suc d) s l (snd (unzip r)))

data Fits : ∀ d a → Origin → Pattern → Context → Mask d a → Set where
  annotation : ∀ {l} → Fits d a g p Γ l → Fits d a g (annotated a p) Γ l
  ignore : ∀ {b} → Fits d a g (discard b) [] M.any
  capture : Fits d a g bind ((a , g) ∷ []) M.any
  numeral : ∀ {i} → Fits (suc d) int g (number i) [] (M.int i)
  truth : ∀ {c} → Fits (suc d) bool g (test c) [] (M.bool c)
  pair : ∀ {o u v l r} (s : F.Plan o a b u v) →
    Fits (suc d) u (take-field o g) p Γ l → Fits (suc d) v (leave-fields o g) q Δ r →
    Fits (suc d) (product a b) g (ordered o tuple p q) (Γ ++ Δ) (columns (suc d) s l r)
  in-left : ∀ {l} → Fits d a (project g first-slot) p Γ l →
    Fits (suc d) (sum a b) g (tag left p) Γ (M.left l)
  in-right : ∀ {r} → Fits d b (project g first-slot) p Γ r →
    Fits (suc d) (sum a b) g (tag right p) Γ (M.right r)
  leaf : ∀ {i l} → Fits d a (project g first-slot) p Γ l →
    Fits (suc d) (tree a i) g (tag left p) Γ (M.left l)
  fork : ∀ {i l} → Fits d (i ⇒ tree a i) (project g first-slot) p Γ l →
    Fits (suc d) (tree a i) g (tag right p) Γ (M.right l)
  stop : Fits (suc d) (list a) g empty [] (M.left M.any)
  cons : ∀ {o u v l r} (s : F.Plan o a (list a) u v) →
    Fits d u (take-field o g) p Γ l → Fits d v (leave-fields o g) q Δ r →
    Fits (suc d) (list a) g (ordered o item p q) (Γ ++ Δ) (M.right (columns d s l r))

fit : ∀ d a g p → Choice (Σ Context λ Γ → Σ (Mask d a) (Fits d a g p Γ))
fit d a g (annotated b p) =
  then-match (type-equal b a) λ { refl →
    then-match (fit d a g p) λ { (_ , _ , h) → hit (_ , _ , annotation h) } }
fit _ _ _ (discard _) = hit (_ , _ , ignore)
fit _ _ _ bind = hit (_ , _ , capture)
fit (suc d) int _ (number i) = hit (_ , _ , numeral)
fit (suc d) bool _ (test c) = hit (_ , _ , truth)
fit (suc d) (product a b) g (ordered o tuple p q) =
  then-match (F.plan o a b) λ { (u , v , s) →
  then-match (fit (suc d) u (take-field o g) p) λ { (_ , _ , l) →
  then-match (fit (suc d) v (leave-fields o g) q) λ { (_ , _ , r) →
  hit (_ , _ , pair s l r) } } }
fit (suc d) (sum a b) g (tag left p) =
  then-match (fit d a (project g first-slot) p) λ { (_ , _ , l) → hit (_ , _ , in-left l) }
fit (suc d) (sum a b) g (tag right p) =
  then-match (fit d b (project g first-slot) p) λ { (_ , _ , r) → hit (_ , _ , in-right r) }
fit (suc d) (tree a i) g (tag left p) =
  then-match (fit d a (project g first-slot) p) λ { (_ , _ , l) → hit (_ , _ , leaf l) }
fit (suc d) (tree a i) g (tag right p) =
  then-match (fit d (i ⇒ tree a i) (project g first-slot) p) λ { (_ , _ , r) → hit (_ , _ , fork r) }
fit (suc d) (list a) _ empty = hit (_ , _ , stop)
fit (suc d) (list a) g (ordered o item p q) =
  then-match (F.plan o a (list a)) λ { (u , v , s) →
  then-match (fit d u (take-field o g) p) λ { (_ , _ , l) →
  then-match (fit d v (leave-fields o g) q) λ { (_ , _ , r) →
  hit (_ , _ , cons s l r) } } }
fit _ _ _ _ = miss

open import Inference.Comparison using (maximum)

depth : Pattern → ℕ
depth (annotated _ p) = depth p
depth (discard _) = 0
depth bind = 0
depth (ordered _ tuple p q) = maximum 1 (maximum (depth p) (depth q))
depth (ordered _ item p q) = suc (maximum (depth p) (depth q))
depth (tag _ p) = suc (depth p)
depth _ = 1

module Scope {Name : Set} where
  open Language Name

  width : Rows → ℕ
  width end = 0
  width (arm p _ _ bs) = maximum (depth p) (width bs)

  origin : Context → Term → Origin
  origin Γ (var i) with at i Γ
  ... | hit (_ , g) = g
  ... | miss = free
  origin Γ (put _ l r) = from-fields (origin Γ l) (origin Γ r)
  origin Γ (inject _ _ x) = from-fields (origin Γ x) free
  origin Γ (grow _ _ _ x) = from-fields (origin Γ x) free
  origin Γ (app f _) = project (origin Γ f) applied
  origin Γ _ = free
