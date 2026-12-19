{-# OPTIONS --safe --without-K #-}

module Arithmetic.Euclidean where

open import Foundation
open import Arithmetic.Natural
open import Arithmetic.Integer

private
  variable
    m n ρ ρ′ : ℕ
    x y d : ℤ

-- A block below zero is read backwards. The complement is taken in
-- [0 .. m] since the negative constructor itself represents -(n+1).
value : ℕ → ℤ → ℕ → ℤ
value m q r = scale m q +ℤ pos r

positive : (m q r : ℕ) → value m (pos q) r ≡ pos (block m q r)
positive m q r = cong pos (plus-correct (q * suc m) r)

cancel-difference : (r n : ℕ) → difference r (suc (r + n)) ≡ neg n
cancel-difference zero n = refl
cancel-difference (suc r) n = cancel-difference r n

negative : (q : ℕ) (p : ρ ≤ m) →
           value m (neg q) ρ ≡ neg (block m q (complement m ρ p))
negative {r} {m} q p =
  trans (cong (λ n → difference r (suc n)) equation)
        (cancel-difference r (block m q c))
  where
  c = complement m r p
  a = q * suc m
  equation : m + a ≡ r + (a + c)
  equation = trans (cong (_+ a) (sym (complete p)))
                   (trans (+-assoc r c a) (cong (r +_) (+-comm c a)))

record Solution (m : ℕ) (x : ℤ) : Set where
  constructor solution
  field
    q : ℤ
    r : ℕ
    bound : r ≤ m
    equation : value m q r ≡ x

solve : (m : ℕ) (x : ℤ) → Solution m x
solve m (pos n) with divide m n
... | quotient q r p e = solution (pos q) r p (trans (positive m q r) (cong pos e))
solve m (neg n) with divide m n
... | quotient q r p e = solution (neg q) _ (bounded p)
  (trans (negative q (bounded p)) (cong neg (trans (cong (block m q) (involution p)) e)))

complement-inj : (p : ρ ≤ m) (p′ : ρ′ ≤ m) →
                 complement m ρ p ≡ complement m ρ′ p′ → ρ ≡ ρ′
complement-inj {r} {m} {r′} p p′ same = cancel-right (complement m r′ p′)
  (trans (cong (r +_) (sym same)) (trans (complete p) (sym (complete p′))))

one-block : (q q′ : ℤ) (p : ρ ≤ m) (p′ : ρ′ ≤ m) →
            value m q ρ ≡ value m q′ ρ′ → (q ≡ q′) × (ρ ≡ ρ′)
one-block {r} {m} {r′} (pos a) (pos b) p p′ e with
  unique {m} {a} {b} p p′ (pos-inj
    (trans (sym (positive m a r)) (trans e (positive m b r′))))
... | eq , rem = cong pos eq , rem
one-block {r} {m} (pos a) (neg b) p p′ e = abort (distinct
  (trans (sym (positive m a r)) (trans e (negative b p′))))
one-block {_} {m} {r′} (neg a) (pos b) p p′ e = abort (distinct
  (trans (sym (positive m b r′)) (trans (sym e) (negative a p))))
one-block {_} {m} (neg a) (neg b) p p′ e with
  unique {m} {a} {b} (bounded p) (bounded p′) (neg-inj
    (trans (sym (negative a p)) (trans e (negative b p′))))
... | eq , rem = cong neg eq , complement-inj p p′ rem

-- A nonzero witness is only needed on the unreachable zero branch.
Nonzero : ℤ → Set
Nonzero d = ¬ (d ≡ pos 0)

is-nonzero : ℤ → Bool
is-nonzero (pos zero) = false
is-nonzero (pos (suc m)) = true
is-nonzero (neg m) = true

certify : is-nonzero d ≡ true → Nonzero d
certify {pos zero} ()
certify {pos (suc m)} _ ()
certify {neg m} _ ()

reflect : Nonzero d → is-nonzero d ≡ true
reflect {pos zero} p = abort (p refl)
reflect {pos (suc m)} p = refl
reflect {neg m} p = refl

absolute : ℤ → ℕ
absolute (pos n) = n
absolute (neg n) = suc n

record Euclidean (x d : ℤ) : Set where
  constructor result
  field
    q : ℤ
    r : ℕ
    bound : r < absolute d
    equation : q *ℤ d +ℤ pos r ≡ x
open Euclidean public

divide-all : (x d : ℤ) → Nonzero d → Euclidean x d
divide-all x (pos zero) nz = abort (nz refl)
divide-all x (pos (suc m)) nz with solve m x
... | solution q r p e = result q r (rise p) e
divide-all x (neg m) nz with solve m x
... | solution q r p e = result (invert q) r (rise p)
  (trans (cong (λ a → value m a r) (double q)) e)

unique-all : (a b : Euclidean x d) → (q a ≡ q b) × (r a ≡ r b)
unique-all {d = pos zero} (result _ _ () _) b
unique-all {d = pos (suc m)} (result q r p e) (result q′ r′ p′ e′) =
  one-block q q′ (unrise p) (unrise p′) (trans e (sym e′))
unique-all {d = neg m} (result q r p e) (result q′ r′ p′ e′) with
  one-block (invert q) (invert q′) (unrise p) (unrise p′) (trans e (sym e′))
... | eq , rem = invert-inj eq , rem

-- The invariant on the computed remainder itself rules out a zero divisor.
safe : Euclidean x d → Nonzero d
safe (result q r p e) refl = impossible p
  where
  impossible : ∀ {r} → suc r ≤ zero → ⊥
  impossible ()

-- Compile-time and dynamic calls can use different evidence and algorithms.
-- They agree as soon as both supply the Euclidean specification.
observe : Euclidean x d → ℤ × ℤ
observe a = q a , pos (r a)

agree : (a b : Euclidean x d) → observe a ≡ observe b
agree a b with unique-all a b
... | eq , rem = cong₂ (λ x y → x , pos y) eq rem

private
  compute : (x d : ℤ) → is-nonzero d ≡ true → ℤ × ℤ
  compute x d p = observe (divide-all x d (certify p))

  positive-negative : compute (pos 7) (neg 2) refl ≡ (neg 1 , pos 1)
  positive-negative = refl

  negative-positive : compute (neg 6) (pos 3) refl ≡ (neg 2 , pos 2)
  negative-positive = refl

  negative-negative : compute (neg 6) (neg 2) refl ≡ (pos 3 , pos 2)
  negative-negative = refl

  exact : compute (neg 5) (neg 2) refl ≡ (pos 2 , pos 0)
  exact = refl
