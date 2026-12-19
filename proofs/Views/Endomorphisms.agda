{-# OPTIONS --safe --without-K #-}

module Views.Endomorphisms where

open import Foundation
open import Views.Families
open import Arithmetic.Integer using (ℤ; pos; _+ℤ_; _*ℤ_)
open import PathRules using (Rules)
open Monoid
open Category
open Functor

-- Source arguments follow evaluation order f then g, whereas compose
-- receives g first. Swapping just the operations would also swap the laws.
endo : ∀ {i} (C : Category i lzero) (A : Obj C) → Monoid (Hom C A A)
unit (endo C A) = ident C
mul (endo C A) f g = compose C g f
left (endo C A) = id-right C
right (endo C A) = id-left C
assoc (endo C A) f g h = sym (associative C h g f)

record Homomorphism {A B : Set} (M : Monoid A) (N : Monoid B) : Set where
  field
    apply : A → B
    neutral : apply (unit M) ≡ unit N
    product : (a b : A) → apply (mul M a b) ≡ mul N (apply a) (apply b)

open Homomorphism

-- This uses both erased fields of an arbitrary functor. It does not
-- require that arrows in either category can be applied to arguments.
induced : ∀ {i j} {C : Category i lzero} {D : Category j lzero}
          (F : Functor C D) (A : Obj C) → Homomorphism (endo C A) (endo D (obj F A))
apply (induced F A) = act F
neutral (induced F A) = preserves-id F
product (induced F A) f g = preserves-compose F g f

same : ∀ {i j} (C : Category i j) → Functor C C
obj (same C) = id
act (same C) = id
preserves-id (same C) = refl
preserves-compose (same C) g f = refl

twice inc : ℤ → ℤ
twice x = x *ℤ pos 2
inc x = x +ℤ pos 1

observe : Functor types types → Set
observe F = obj F ℤ

program : (F : Functor types types) → observe F → observe F
program F = apply (induced F ℤ) (mul (endo types ℤ) twice inc)

forward : program (same types) (pos 20) ≡ pos 41
forward = refl

backward : mul (endo types ℤ) inc twice (pos 20) ≡ pos 42
backward = refl

order-matters : ¬ (mul (endo types ℤ) twice inc ≡ mul (endo types ℤ) inc twice)
order-matters p with cong (λ f → f (pos 20)) p
... | ()

module Lifted (R : Rules) where
  open Named R using (option-functor)

  success : program option-functor (some (pos 20)) ≡ some (pos 41)
  success = refl

  failure : program option-functor none ≡ none
  failure = refl
