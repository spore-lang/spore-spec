{-# OPTIONS --safe --without-K #-}

module Arithmetic.Integer where

open import Foundation
open import Arithmetic.Natural using (+-zero; +-suc)

-- Negative inputs encode the predecessor of their absolute value.
data ℤ : Set where
  pos neg : ℕ → ℤ

private
  variable
    i : Level
    m n : ℕ
    x y : ℤ

induction : (C : ℤ → Set i) → ((n : ℕ) → C (pos n)) →
            ((n : ℕ) → C (neg n)) → (x : ℤ) → C x
induction C p q (pos n) = p n
induction C p q (neg n) = q n

distinct : ¬ (pos m ≡ neg n)
distinct ()

rebuild : (x : ℤ) → induction (λ _ → ℤ) pos neg x ≡ x
rebuild (pos n) = refl
rebuild (neg n) = refl

private
  index : ℤ → ℕ
  index (pos n) = n
  index (neg n) = n

pos-inj : pos m ≡ pos n → m ≡ n
pos-inj = cong index

neg-inj : neg m ≡ neg n → m ≡ n
neg-inj = cong index

invert : ℤ → ℤ
invert (pos zero) = pos 0
invert (pos (suc n)) = neg n
invert (neg n) = pos (suc n)

double : (x : ℤ) → invert (invert x) ≡ x
double (pos zero) = refl
double (pos (suc n)) = refl
double (neg n) = refl

invert-inj : invert x ≡ invert y → x ≡ y
invert-inj {x} {y} p = trans (sym (double x)) (trans (cong invert p) (double y))

-- Reduce the second argument first. Open terms must retain their specified
-- neutral forms even when a closed arithmetic identity is available.
plus : ℕ → ℕ → ℕ
plus a zero = a
plus a (suc b) = suc (plus a b)

plus-correct : (a b : ℕ) → plus a b ≡ a + b
plus-correct a zero = sym (+-zero a)
plus-correct a (suc b) = trans (cong suc (plus-correct a b)) (sym (+-suc a b))

difference : ℕ → ℕ → ℤ
difference a zero = pos a
difference zero (suc b) = neg b
difference (suc a) (suc b) = difference a b

infixl 6 _+ℤ_
_+ℤ_ : ℤ → ℤ → ℤ
pos a +ℤ pos b = pos (plus a b)
pos a +ℤ neg b = difference a (suc b)
neg a +ℤ pos b = difference b (suc a)
neg a +ℤ neg b = neg (suc (plus a b))

leNat : ℕ → ℕ → Bool
leNat zero b = true
leNat (suc a) zero = false
leNat (suc a) (suc b) = leNat a b

opposite : Bool → Bool
opposite false = true
opposite true = false

le : ℤ → ℤ → Bool
le (pos a) (pos b) = leNat a b
le (pos a) (neg b) = false
le (neg a) (pos b) = true
le (neg a) (neg b) = leNat b a

lt ge gt : ℤ → ℤ → Bool
lt x y = opposite (le y x)
ge x y = le y x
gt x y = lt y x

inc : ℤ → ℤ
inc x = x +ℤ pos 1

le-successors : (x y : ℤ) → le (inc x) (inc y) ≡ le x y
le-successors (pos a) (pos b) = refl
le-successors (pos a) (neg zero) = refl
le-successors (pos a) (neg (suc b)) = refl
le-successors (neg zero) (pos b) = refl
le-successors (neg zero) (neg zero) = refl
le-successors (neg zero) (neg (suc b)) = refl
le-successors (neg (suc a)) (pos b) = refl
le-successors (neg (suc a)) (neg zero) = refl
le-successors (neg (suc a)) (neg (suc b)) = refl

nextNat : (a b : ℕ) → leNat (suc a) b ≡ opposite (leNat b a)
nextNat a zero = refl
nextNat zero (suc b) = refl
nextNat (suc a) (suc b) = nextNat a b

next : (x y : ℤ) → le (inc x) y ≡ lt x y
next (pos a) (pos b) = nextNat a b
next (pos a) (neg b) = refl
next (neg zero) (pos b) = refl
next (neg zero) (neg b) = refl
next (neg (suc a)) (pos b) = refl
next (neg (suc a)) (neg zero) = refl
next (neg (suc a)) (neg (suc b)) = nextNat b a

-- The three evidence-producing library lemmas.
succ-nonneg : (x : ℤ) → ge x (pos 0) ≡ true → ge (inc x) (pos 0) ≡ true
succ-nonneg (pos a) h = refl
succ-nonneg (neg a) ()

succ-lt-succ : (x y : ℤ) → lt x y ≡ true → lt (inc x) (inc y) ≡ true
succ-lt-succ x y h = trans (cong opposite (le-successors y x)) h

add-one-le-of-lt : (x y : ℤ) → lt x y ≡ true → le (inc x) y ≡ true
add-one-le-of-lt x y h = trans (next x y) h

Byte : Set
Byte = Σ ℤ λ x → (ge x (pos 0) ≡ true) × (lt x (pos 256) ≡ true)

increment : (b : Byte) → lt (fst b) (pos 255) ≡ true → Byte
increment (x , lo , hi) ok = inc x , succ-nonneg x lo , succ-lt-succ x (pos 255) ok

-- The right operand is the divisor. Scaling by -(m+1) negates the
-- quotient first, leaving the remainder in the same nonnegative range.
scale : ℕ → ℤ → ℤ
scale m (pos q) = pos (q * suc m)
scale m (neg q) = neg (m + q * suc m)

infixl 7 _*ℤ_
_*ℤ_ : ℤ → ℤ → ℤ
x *ℤ pos zero = pos 0
x *ℤ pos (suc m) = scale m x
x *ℤ neg m = scale m (invert x)
