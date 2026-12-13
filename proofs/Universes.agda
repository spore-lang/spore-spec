{-# OPTIONS --safe --without-K #-}

module Universes where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Sigma using (Σ)
open import Core
open Identity first

-- Each stage supplies a small type of codes and a decoder.
record Universe : Set₁ where
  constructor universe
  field
    Code : Set
    El : Code → Set

-- Induction-recursion at a single stage. Base specifies earlier universes.
module Close (Base : Set) (decode : Base → Set) where
  data Ty : Set
  el : Ty → Set

  data Ty where
    base : Base → Ty
    empty unit : Ty
    pi sigma tree : (A : Ty) → (el A → Ty) → Ty
    identity : (A : Ty) → el A → el A → Ty

  el (base b) = decode b
  el empty = Empty
  el unit = ⊤
  el (pi A B) = (a : el A) → el (B a)
  el (sigma A B) = Σ (el A) (λ a → el (B a))
  el (tree A B) = W (el A) (λ a → el (B a))
  el (identity A x y) = Id (el A) x y

  stage : Universe
  stage = universe Ty el

open Universe

-- Internal reuse of small interpretations is separate from object conversion.
data Seed (U : Universe) : Set where
  previous : Seed U
  include : Code U → Seed U

readSeed : (U : Universe) → Seed U → Set
readSeed U previous = Code U
readSeed U (include c) = El U c

hierarchy : Nat → Universe
hierarchy zero = Close.stage Empty (λ ())
hierarchy (suc n) = Close.stage (Seed (hierarchy n)) (readSeed (hierarchy n))

module Upper (n : Nat) where
  private
    U = hierarchy n
  open Close (Seed U) (readSeed U) using (base; identity; pi; el)

  universe-code : Code (hierarchy (suc n))
  universe-code = base previous

  -- A quantified family in the higher stage can mention small objects.
  poly-type : Code (hierarchy (suc n))
  poly-type = pi universe-code (λ A → pi (base (include A)) (λ x →
    identity (base (include A)) x x))

  poly-value : El (hierarchy (suc n)) poly-type
  poly-value A x = refl

  -- A dependent motive may return codes from the next stage.
  eliminate : (A : Code U) (a : El U A)
    (C : (x : El U A) → Id (El U A) a x → Code (hierarchy (suc n))) →
    el (C a refl) → (b : El U A) (p : Id (El U A) a b) → el (C b p)
  eliminate A a C d b p = inductor (λ {x} q → el (C x q)) d p

  at-refl : (A : Code U) (a : El U A)
    (C : (x : El U A) → Id (El U A) a x → Code (hierarchy (suc n)))
    (d : el (C a refl)) → Id (el (C a refl)) (eliminate A a C d a refl) d
  at-refl A a C d = refl
