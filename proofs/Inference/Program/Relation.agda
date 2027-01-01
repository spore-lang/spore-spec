{-# OPTIONS --safe --without-K #-}

-- A binary logical relation. The arrow clause runs the two functions
-- on *any* related arguments. It neither equates closure syntax nor
-- requires a finite enumeration of possible callbacks.
open import Inference.Program.Syntax

module Inference.Program.Relation {Name : Set} (D : Language.Program Name) where

open import Foundation
open Language Name
open import Inference.Program.Machine D
open import Inference.Program.Patterns using (shape)
import Evidence.Matrix as M

Rel = Value → Value → Set

private
  variable
    x y u v : Value

record Produces (R : Rel) (l r : Job) : Set where
  constructor yield
  field
    lhs rhs : Value
    run-l : Runs l lhs
    run-r : Runs r rhs
    related : R lhs rhs
open Produces public

data Scalar {A : Set} (f : A → Value) : Rel where
  scalar : ∀ i → Scalar f (f i) (f i)

data Trivial : Rel where
  trivial : Trivial one one

data Spine (R : Rel) : Rel where
  empty′ : Spine R none none
  cell′ : R x y → Spine R u v → Spine R (pack item x u) (pack item y v)

data Both (R S : Rel) : Rel where
  pair′ : R x y → S u v → Both R S (pack tuple x u) (pack tuple y v)

data Either (R S : Rel) : Rel where
  first′ : R x y → Either R S (wrap left x) (wrap left y)
  second′ : S x y → Either R S (wrap right x) (wrap right y)

-- An inductive W relation. Each pair of related indices must lead to
-- related subtrees, with an execution of each branch witnessing the step.
data Tree (R S : Rel) : Rel where
  tip : R x y → Tree R S (wrap left x) (wrap left y)
  split′ : (∀ {u v} → S u v → Produces (Tree R S) (apply x u) (apply y v)) →
    Tree R S (wrap right x) (wrap right y)

Related : Ty → Rel
Related int = Scalar lit
Related bool = Scalar flag
Related unit = Trivial
Related (tree a i) = Tree (Related a) (Related i)
Related (list a) = Spine (Related a)
Related (product a b) = Both (Related a) (Related b)
Related (sum a b) = Either (Related a) (Related b)
Related (a ⇒ b) = λ f h → ∀ {x y} → Related a x y →
  Produces (Related b) (apply f x) (apply h y)

-- Turn a related pair of callers around without identifying functions.
-- An arrow consumes the arguments in the opposite order. A tree does
-- the same at every selector, retaining both actual executions.
private
  Symmetric : Rel → Set
  Symmetric R = ∀ {x y} → R x y → R y x

  back : ∀ {R j k} → Symmetric R → Produces R j k → Produces R k j
  back h (yield x y l r p) = yield y x r l (h p)

  spine-back : ∀ {R} → Symmetric R → Symmetric (Spine R)
  spine-back _ empty′ = empty′
  spine-back h (cell′ x xs) = cell′ (h x) (spine-back h xs)

  tree-back : ∀ {R S} → Symmetric R → Symmetric S → Symmetric (Tree R S)
  tree-back h _ (tip x) = tip (h x)
  tree-back h s (split′ f) = split′ λ e →
    let p = f (s e)
    in yield (rhs p) (lhs p) (run-r p) (run-l p) (tree-back h s (related p))

converse : ∀ a → Symmetric (Related a)
converse int (scalar i) = scalar i
converse bool (scalar b) = scalar b
converse unit trivial = trivial
converse (list a) = spine-back (converse a)
converse (product a b) (pair′ x y) = pair′ (converse a x) (converse b y)
converse (sum a b) (first′ x) = first′ (converse a x)
converse (sum a b) (second′ x) = second′ (converse b x)
converse (tree a i) = tree-back (converse a) (converse i)
converse (a ⇒ b) f p = back (converse b) (f (converse a p))

Computes : Ty → Job → Job → Set
Computes a = Produces (Related a)

-- Both executions see one and the same element of the coverage
-- matrix. In particular no shape needs a default for ill-typed data.
view : ∀ d a {x y} → Related a x y → M.El (shape d a)
view zero _ _ = tt
view (suc d) int (scalar i) = i
view (suc d) bool (scalar b) = b
view (suc d) unit _ = tt
view (suc d) (_ ⇒ _) _ = tt
view (suc d) (product a b) (pair′ l r) = view (suc d) a l , view (suc d) b r
view (suc d) (sum a b) (first′ l) = inl (view d a l)
view (suc d) (sum a b) (second′ r) = inr (view d b r)
view (suc d) (list a) empty′ = inl tt
view (suc d) (list a) (cell′ l r) = inr (view d a l , view d (list a) r)
view (suc d) (tree a i) (tip l) = inl (view d a l)
view (suc d) (tree a i) (split′ r) = inr (view d (i ⇒ tree a i) r)
