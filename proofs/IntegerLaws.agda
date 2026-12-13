{-# OPTIONS --safe --without-K #-}

module IntegerLaws where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (_+_; _<_)
open import Core using (Empty)
open import Numbers
open import Builtin
open import Equations using (s-rebuild)

-- Represent z by a difference of two naturals. State the laws by cross
-- addition, without reimplementing the source's four signed algorithms.
positive negative : Int → Nat
positive (pos a) = a
positive (negsuc a) = 0
negative (pos a) = 0
negative (negsuc a) = suc a

separate : ∀ a b → s-Int·of-nat a ≡ s-Int·neg-succ b → Empty
separate a b ()

rebuild : ∀ x → s-Id Int (s-Int·inductor (λ _ → Int) pos negsuc x) x
rebuild = s-rebuild

plus-zero : ∀ a → a + 0 ≡ a
plus-zero zero = refl
plus-zero (suc a) rewrite plus-zero a = refl

plus-suc : ∀ a b → a + suc b ≡ suc (a + b)
plus-suc zero b = refl
plus-suc (suc a) b rewrite plus-suc a b = refl

nat-add : ∀ a b → s-Nat·plus a b ≡ a + b
nat-add a zero rewrite plus-zero a = refl
nat-add a (suc b) rewrite nat-add a b | plus-suc a b = refl

both-successors : ∀ z a b → positive z + b ≡ a + negative z →
  positive z + suc b ≡ suc a + negative z
both-successors z a b p rewrite plus-suc (positive z) b | p = refl

difference : ∀ a b → positive (s-Int·difference a b) + b ≡ a + negative (s-Int·difference a b)
difference a zero = refl
difference zero (suc b) = refl
difference (suc a) (suc b) = both-successors (s-Int·difference a b) a b (difference a b)

addition : ∀ x y →
  positive (s-Int·add x y) + (negative x + negative y) ≡
  (positive x + positive y) + negative (s-Int·add x y)
addition (pos a) (pos b) rewrite nat-add a b = refl
addition (pos a) (negsuc b) rewrite plus-zero a = difference a (suc b)
addition (negsuc a) (pos b) rewrite plus-zero a = difference b (suc a)
addition (negsuc a) (negsuc b) rewrite plus-suc a b | nat-add a b = refl

negation : ∀ x → positive (s-Int·negate x) ≡ negative x
negation (pos zero) = refl
negation (pos (suc n)) = refl
negation (negsuc n) = refl

involution : ∀ x → s-Int·negate (s-Int·negate x) ≡ x
involution (pos zero) = refl
involution (pos (suc n)) = refl
involution (negsuc n) = refl

nat-le : ∀ a b → s-Nat·le a b ≡ (a < suc b)
nat-le zero b = refl
nat-le (suc a) zero = refl
nat-le (suc a) (suc b) = nat-le a b

le : ∀ x y → s-Int·le x y ≡ ((positive x + negative y) < suc (positive y + negative x))
le (pos a) (pos b) rewrite plus-zero a | plus-zero b = nat-le a b
le (pos a) (negsuc b) rewrite plus-suc a b = refl
le (negsuc a) (pos b) = refl
le (negsuc a) (negsuc b) = nat-le b a

invert-order : ∀ a b → s-Int·invert (b < suc a) ≡ (a < b)
invert-order a zero = refl
invert-order zero (suc b) = refl
invert-order (suc a) (suc b) = invert-order a b

lt : ∀ x y → s-Int·lt x y ≡ ((positive x + negative y) < (positive y + negative x))
lt x y rewrite le y x = invert-order (positive x + negative y) (positive y + negative x)

ge : ∀ x y → s-Int·ge x y ≡ ((positive y + negative x) < suc (positive x + negative y))
ge x y = le y x

gt : ∀ x y → s-Int·gt x y ≡ ((positive y + negative x) < (positive x + negative y))
gt x y = lt y x

-- Use the actual successor lemma at a bound expressed in natural numbers.
endpoint : ∀ x y → holds ((positive x + negative y) < (positive y + negative x)) →
  holds (s-Int·le (s-Int·add x (pos 1)) y)
endpoint x y h = s-Int·add-one-le-of-lt x y premise
  where
  premise : holds (s-Int·lt x y)
  premise rewrite lt x y = h
