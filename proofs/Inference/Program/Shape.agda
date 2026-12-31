{-# OPTIONS --safe --without-K #-}

-- The same finite shape builds the machine input and the expression
-- for that input in a callback signature. Neither side gets to choose
-- a different split when a tested field has a payload of its own.
module Inference.Program.Shape where

open import Foundation
open import Inference.Program.Syntax using (Side)

data Head : Set where
  product′ : Head
  alternative : Side → Head
  boolean : Bool → Head
  prefixed : Head → ℕ → Head

pattern indexed b = prefixed (boolean b) 0

cut : ∀ {X : Set} → ℕ → List X → List X × List X
cut zero xs = [] , xs
cut (suc n) [] = [] , []
cut (suc n) (x ∷ xs) = (x ∷ fst (cut n xs)) , snd (cut n xs)

join : ∀ {X : Set} (xs ys : List X) → cut (length xs) (xs ++ ys) ≡ (xs , ys)
join [] ys = refl
join (x ∷ xs) ys rewrite join xs ys = refl

record Builder (X : Set) : Set where
  constructor builder
  field
    empty : X
    bit : Bool → X
    pair : X → X → X
    inject : Side → X → X

  payload : List X → X
  payload [] = empty
  payload (x ∷ []) = x
  payload (x ∷ y ∷ xs) = pair x (payload (y ∷ xs))

  make : Head → List X → X
  make product′ xs = payload xs
  make (alternative side) xs = inject side (payload xs)
  make (boolean b) _ = bit b
  make (prefixed h n) xs = pair (make h (fst (cut n xs))) (payload (snd (cut n xs)))

data Aligned {X Y : Set} (R : X → Y → Set) : List X → List Y → Set where
  nil : Aligned R [] []
  cons : ∀ {x y xs ys} → R x y → Aligned R xs ys → Aligned R (x ∷ xs) (y ∷ ys)

-- Relate the two interpretations at every constructor. In particular,
-- the relation can be partial readback followed by instantiation.
module Preserve {X Y} (a : Builder X) (b : Builder Y) (R : X → Y → Set)
    (unit : R (Builder.empty a) (Builder.empty b))
    (bit : ∀ v → R (Builder.bit a v) (Builder.bit b v))
    (pair : ∀ {l r x y} → R l x → R r y → R (Builder.pair a l r) (Builder.pair b x y))
    (tag : ∀ s {x y} → R x y → R (Builder.inject a s x) (Builder.inject b s y)) where
  module A = Builder a
  module B = Builder b

  private
    divide : ∀ n {xs ys} → Aligned R xs ys →
      Aligned R (fst (cut n xs)) (fst (cut n ys)) × Aligned R (snd (cut n xs)) (snd (cut n ys))
    divide zero p = nil , p
    divide (suc n) nil = nil , nil
    divide (suc n) (cons p ps) with divide n ps
    ... | l , r = cons p l , r

    tuple : ∀ {xs ys} → Aligned R xs ys → R (A.payload xs) (B.payload ys)
    tuple nil = unit
    tuple (cons p nil) = p
    tuple (cons p (cons q ps)) = pair p (tuple (cons q ps))

  whole : ∀ h {xs ys} → Aligned R xs ys → R (A.make h xs) (B.make h ys)
  whole product′ ps = tuple ps
  whole (alternative s) ps = tag s (tuple ps)
  whole (boolean v) ps = bit v
  whole (prefixed h n) ps = pair (whole h (fst (divide n ps))) (tuple (snd (divide n ps)))
