{-# OPTIONS --safe --without-K #-}

module Arithmetic.Primitive where

open import Foundation
open import Arithmetic.Integer
open import Arithmetic.Euclidean

-- A successful default match on Bool has an empty record of bindings.
When : Bool → Set
When false = ⊥
When true = ⊤

truth : ∀ {b} → When b → b ≡ true
truth {false} ()
truth {true} _ = refl

intro : ∀ {b} → b ≡ true → When b
intro refl = tt

elim : ∀ {i} (C : Bool → Set i) → C false → C true → (b : Bool) → C b
elim C f t false = f
elim C f t true = t

data Part : Set where
  quotient remainder : Part

project : ∀ {x d} → Part → Euclidean x d → ℤ
project quotient a = q a
project remainder a = pos (r a)

compute : Part → (x y : ℤ) → When (is-nonzero y) → ℤ
compute op x y p = project op (divide-all x y (certify (truth p)))

ignores-evidence : (op : Part) (x y : ℤ) (p p′ : When (is-nonzero y)) →
                   compute op x y p ≡ compute op x y p′
ignores-evidence op x y p p′ with
  unique-all (divide-all x y (certify (truth p))) (divide-all x y (certify (truth p′)))
... | same , rem with op
...   | quotient = same
...   | remainder = cong pos rem
