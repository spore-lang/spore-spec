{-# OPTIONS --safe --without-K #-}

-- Rust stores a conjunction as a finite map. Project both sides to
-- increasing binder positions, dropping only identical assignments.
-- Preserve the order of clauses, including each clause's own call.
module Cartesian.Guard where

open import Foundation
open import Agda.Builtin.Nat using () renaming (_<_ to _<?_)
open import Evidence.Decision using (nat?)
open import Cartesian.Decision using (bool?; and?)
open import Cartesian.Faces using (Dim)
open import Cartesian.Cover ℕ nat? using (Clause; Fits)

record Ordered (c : Clause) : Set₁ where
  constructor order
  field
    tests : Clause
    collect : ∀ {V} {σ : ℕ → Dim V} → Fits c σ → Fits tests σ
    restore : ∀ {V} {σ : ℕ → Dim V} → Fits tests σ → Fits c σ
open Ordered public

private
  keep : ∀ {c} → Ordered c
  keep {c} = order c id id

  insert : ∀ a c → Ordered (a ∷ c)
  insert a [] = keep
  insert a@(i , b) (x@(j , d) ∷ cs) with and? (nat? i j) (bool? b d)
  ... | yes (refl , refl) = order (x ∷ cs) snd (λ h → fst h , h)
  ... | no _ with i <? j
  ...   | true = keep
  ...   | false with insert a cs
  ...     | order ds f g = order (x ∷ ds)
    (λ { (h , k , rest) → k , f (h , rest) })
    (λ { (k , rest) → fst (g rest) , k , snd (g rest) })

arrange : (c : Clause) → Ordered c
arrange [] = keep
arrange (a ∷ c) with arrange c
... | order cs f g with insert a cs
...   | order ds h k = order ds
  (λ p → h (fst p , f (snd p))) (λ q → fst (k q) , g (snd (k q)))
