{-# OPTIONS --safe --without-K #-}

module Data.Mutual where

open import Foundation
open import Data.Indices using (Fin)
open import Data.Induction using (node; module Eliminate)
open import PathRules using (Rules)

data Kind : Set where
  tree forest : Kind

open import Data.Positivity Kind

-- A tree has a numeric tip or a forest of branches. A forest contains
-- some number of trees, including zero. Both names share one induction.
schema : Kind → Code
schema tree = sum (fixed ℕ) (rec forest)
schema forest = nest ℕ Fin (rec tree)

valid : (i : Kind) → Strict true (schema i)
valid tree = tt , tt
valid forest = tt

module Trees = Group schema valid
open Trees using (Data; intro; project)

tip : ℕ → Data tree
tip n = intro tree (inl n)

fork : Data forest → Data tree
fork children = intro tree (inr children)

siblings : (n : ℕ) → (Fin n → Data tree) → Data forest
siblings n xs = intro forest (n , xs)

read-siblings : (R : Rules) (n : ℕ) (xs : Fin n → Data tree) →
                project forest (siblings n xs) ≡ (n , xs)
read-siblings R n xs = Trees.β R forest (n , xs)

-- Structural recursion may cross either edge of the cycle. The hypothesis
-- supplied by the compiled signature is indexed by a position in the
-- current layer. Thus no recursive call can revisit the original node.
weight : (k : Kind) → Data k → ℕ
weight = Eliminate.induction {D = Trees.D} (λ _ _ → ℕ) λ where
  tree (inl n) _ _ → n
  tree (inr tt) _ ih → suc (ih tt)
  forest (zero , _) _ _ → 0
  forest (suc n , _) _ ih → ih (Data.Indices.first n , tt)

empty-tree : weight tree (fork (siblings 0 (λ ()))) ≡ 1
empty-tree = refl

first-path : (n : ℕ) → weight tree (fork (siblings 1 (λ _ → tip n))) ≡ suc n
first-path n = refl
