{-# OPTIONS --safe --without-K #-}

module Arithmetic.Natural where

open import Foundation

+-zero : (n : ℕ) → n + 0 ≡ n
+-zero zero = refl
+-zero (suc n) = cong suc (+-zero n)

+-suc : (n m : ℕ) → n + suc m ≡ suc (n + m)
+-suc zero m = refl
+-suc (suc n) m = cong suc (+-suc n m)

+-assoc : (a b c : ℕ) → (a + b) + c ≡ a + (b + c)
+-assoc zero b c = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)

+-comm : (a b : ℕ) → a + b ≡ b + a
+-comm zero b = sym (+-zero b)
+-comm (suc a) b = trans (cong suc (+-comm a b)) (sym (+-suc b a))

+-swap : (a b c : ℕ) → a + (b + c) ≡ b + (a + c)
+-swap a b c = trans (sym (+-assoc a b c))
                     (trans (cong (_+ c) (+-comm a b)) (+-assoc b a c))

infix 4 _≤_ _<_

data _≤_ : ℕ → ℕ → Set where
  bottom : ∀ {m} → 0 ≤ m
  rise : ∀ {n m} → n ≤ m → suc n ≤ suc m

_<_ : ℕ → ℕ → Set
x < y = suc x ≤ y

private
  variable
    a b c : ℕ

≤-refl : (a : ℕ) → a ≤ a
≤-refl zero = bottom
≤-refl (suc a) = rise (≤-refl a)

≤-step : a ≤ b → a ≤ suc b
≤-step bottom = bottom
≤-step (rise p) = rise (≤-step p)

predecessor : ℕ → ℕ
predecessor zero = zero
predecessor (suc n) = n

-- Eliminate order at arbitrary indices before using it at successors.
-- The action thus computes in both the ordinary and the cubical model.
unrise : a ≤ b → predecessor a ≤ predecessor b
unrise bottom = bottom
unrise (rise p) = p

≤-trans : a ≤ b → b ≤ c → a ≤ c
≤-trans bottom q = bottom
≤-trans {c = zero} (rise p) ()
≤-trans {c = suc c} (rise p) q = rise (≤-trans p (unrise q))

strict : ¬ (a < a)
strict {zero} ()
strict {suc a} p = strict {a} (unrise p)

suc-inj : suc a ≡ suc b → a ≡ b
suc-inj = cong predecessor

cancel-left : (a : ℕ) → a + b ≡ a + c → b ≡ c
cancel-left zero p = p
cancel-left (suc a) p = cancel-left a (suc-inj p)

cancel-right : (c : ℕ) → a + c ≡ b + c → a ≡ b
cancel-right {a} {b} c p =
  cancel-left c (trans (+-comm c a) (trans p (+-comm b c)))

compare : a ≤ b → (a ≡ b) ⊎ (a < b)
compare {b = zero} bottom = inl refl
compare {b = suc b} bottom = inr (rise bottom)
compare (rise p) with compare p
... | inl refl = inl refl
... | inr q = inr (rise q)

below-sum : (a b : ℕ) → a ≤ a + b
below-sum zero b = bottom
below-sum (suc a) b = rise (below-sum a b)

-- The bound supplies the premise for exact (not truncated) subtraction.
complement : (m r : ℕ) → r ≤ m → ℕ
complement m zero p = m
complement zero (suc r) ()
complement (suc m) (suc r) p = complement m r (unrise p)

complete : (p : a ≤ b) → a + complement b a p ≡ b
complete bottom = refl
complete (rise p) = cong suc (complete p)

bounded : (p : a ≤ b) → complement b a p ≤ b
bounded bottom = ≤-refl _
bounded (rise p) = ≤-step (bounded p)

involution : (p : a ≤ b) → complement b _ (bounded p) ≡ a
involution {a} {b} p =
  cancel-left (complement b a p)
    (trans (complete (bounded p)) (trans (sym (complete p)) (+-comm a (complement b a p))))

-- Each natural is represented by one block of width (m + 1).
block : ℕ → ℕ → ℕ → ℕ
block m q r = q * suc m + r

block-next : (m q r : ℕ) → block m (suc q) r ≡ suc m + block m q r
block-next m q r = +-assoc (suc m) (q * suc m) r

record Division (m n : ℕ) : Set where
  constructor quotient
  field
    q r : ℕ
    bound : r ≤ m
    equation : block m q r ≡ n

advance : ∀ {n m} → Division m n → Division m (suc n)
advance {m = m} (quotient q r p refl) with compare p
... | inl refl = quotient (suc q) 0 bottom
  (trans (+-zero (suc m + (q * suc m))) (cong suc (+-comm m (q * suc m))))
... | inr lt = quotient q (suc r) lt (+-suc (q * suc m) r)

divide : (m n : ℕ) → Division m n
divide m zero = quotient 0 0 bottom refl
divide m (suc n) = advance (divide m n)

separate : ∀ {m r} → (q u : ℕ) → r ≤ m → ¬ (r ≡ block m (suc q) u)
separate {m} {r} q u bound eq =
  strict (≤-trans large bound)
  where
  large : suc m ≤ r
  large = subst (suc m ≤_) (sym (trans eq (block-next m q u)))
                (below-sum (suc m) (block m q u))

unique : {m q q′ r r′ : ℕ} → r ≤ m → r′ ≤ m →
         block m q r ≡ block m q′ r′ → (q ≡ q′) × (r ≡ r′)
unique {q = zero} {zero} p p′ eq = refl , eq
unique {q = zero} {suc q′} {r′ = r′} p p′ eq = abort (separate q′ r′ p eq)
unique {q = suc q} {zero} {r} p p′ eq = abort (separate q r p′ (sym eq))
unique {m} {suc q} {suc q′} {r} {r′} p p′ eq with
  unique {m} {q} {q′} p p′ (cancel-left (suc m)
    (trans (sym (block-next m q r)) (trans eq (block-next m q′ r′))))
... | same , rem = cong suc same , rem
