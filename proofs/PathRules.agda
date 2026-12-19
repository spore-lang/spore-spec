{-# OPTIONS --safe --cubical=compatible #-}

module PathRules where

open import Agda.Primitive using (Level; Setω)
open import Agda.Builtin.Equality renaming (_≡_ to Id)

-- An interface shared by the intrinsic (without-K) semantics and the
-- separate no-glue cubical interpretation. A path operation in a
-- derivation carries its model explicitly. There is no axiom of existence.
record Rules : Setω where
  field
    Path : ∀ {i} {A : Set i} → A → A → Set i
    constant : ∀ {i} {A : Set i} (a : A) → Path a a
    induction : ∀ {i j} {A : Set i} {a b : A} (C : (x : A) → Path a x → Set j) →
                C a (constant a) → (p : Path a b) → C b p
    induction-refl : ∀ {i j} {A : Set i} {a : A} (C : (x : A) → Path a x → Set j)
                     (d : C a (constant a)) → Path (induction C d (constant a)) d
    transport : ∀ {i j} {A : Set i} {a b : A} (F : A → Set j) → Path a b → F a → F b
    transport-refl : ∀ {i j} {A : Set i} {a : A} (F : A → Set j) (v : F a) →
                     Path (transport F (constant a) v) v
    function : ∀ {i j} {A : Set i} {B : A → Set j} {f g : (x : A) → B x} →
               ((x : A) → Path (f x) (g x)) → Path f g

-- All remaining operations are derived, including both round trips.
module Derived (R : Rules) where
  open Rules R
  private
    variable
      i j : Level
      A : Set i
      a b : A

  id-to-path : Id a b → Path a b
  id-to-path {a = a} refl = constant a

  path-to-id : Path a b → Id a b
  path-to-id {a = a} p = transport (Id a) p refl

  congruence : {B : Set j} (f : A → B) → Path a b → Path (f a) (f b)
  congruence {a = a} f p = induction (λ x _ → Path (f a) (f x)) (constant (f a)) p

  round-id : (p : Id a b) → Path (path-to-id (id-to-path p)) p
  round-id {a = a} refl = transport-refl (Id a) refl

  round-path : (p : Path a b) → Path (id-to-path (path-to-id p)) p
  round-path {a = a} p = induction (λ _ q → Path (id-to-path (path-to-id q)) q)
    (congruence id-to-path (transport-refl (Id a) refl)) p

  funext : {B : A → Set j} {f g : (x : A) → B x} →
           ((x : A) → Id (f x) (g x)) → Id f g
  funext {B = B} {f} {g} h = path-to-id (function {B = B} {f} {g} (λ x → id-to-path (h x)))
