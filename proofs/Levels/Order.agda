{-# OPTIONS --safe --without-K #-}

module Levels.Order where

open import Foundation
open import Arithmetic.Natural public using
  (_≤_; _<_; bottom; rise; ≤-refl; ≤-trans; ≤-step; strict; below-sum; +-zero; +-suc; +-comm)

private
  variable a b c : ℕ

total : (a b : ℕ) → (a ≤ b) ⊎ (b < a)
total zero _ = inl bottom
total (suc _) zero = inr (rise bottom)
total (suc a) (suc b) with total a b
... | inl p = inl (rise p)
... | inr p = inr (rise p)

antisym : a ≤ b → b ≤ a → a ≡ b
antisym bottom bottom = refl
antisym (rise p) (rise q) = cong suc (antisym p q)

forget : a < b → a ≤ b
forget {a} p = ≤-trans (≤-step (≤-refl a)) p

infixr 7 _∨_
_∨_ : ℕ → ℕ → ℕ
zero ∨ b = b
suc a ∨ zero = suc a
suc a ∨ suc b = suc (a ∨ b)

l : (a b : ℕ) → a ≤ a ∨ b
l zero b = bottom
l (suc a) zero = ≤-refl _
l (suc a) (suc b) = rise (l a b)

r : (a b : ℕ) → b ≤ a ∨ b
r zero b = ≤-refl _
r (suc a) zero = bottom
r (suc a) (suc b) = rise (r a b)

lub : a ≤ c → b ≤ c → a ∨ b ≤ c
lub bottom q = q
lub (rise p) bottom = rise p
lub (rise p) (rise q) = rise (lub p q)

which : c ≤ a ∨ b → (c ≤ a) ⊎ (c ≤ b)
which {a = a} {b} p with total a b
... | inl q = inr (≤-trans p (lub q (≤-refl b)))
... | inr q = inl (≤-trans p (lub (≤-refl a) (forget q)))

weaken : (c : ℕ) → a ≤ b → c + a ≤ c + b
weaken zero h = h
weaken (suc c) h = rise (weaken c h)

cancel : (c : ℕ) → c + a ≤ c + b → a ≤ b
cancel zero p = p
cancel (suc c) (rise p) = cancel c p

commute : (a b : ℕ) → a ∨ b ≡ b ∨ a
commute a b = antisym (lub (r b a) (l b a)) (lub (r a b) (l a b))

associate : (a b c : ℕ) → (a ∨ b) ∨ c ≡ a ∨ (b ∨ c)
associate a b c = antisym
  (lub (lub (l a _) (≤-trans (l b c) (r a _))) (≤-trans (r b c) (r a _)))
  (lub (≤-trans (l a b) (l _ c)) (lub (≤-trans (r a b) (l _ c)) (r _ c)))

dominate : a ≤ b → a ∨ b ≡ b
dominate p = antisym (lub p (≤-refl _)) (r _ _)

absorb : (a : ℕ) → a ∨ suc a ≡ suc a
absorb a = dominate (≤-step (≤-refl a))
