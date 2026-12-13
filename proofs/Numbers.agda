{-# OPTIONS --safe --without-K #-}

module Numbers where

open import Core using (Empty)
open import Agda.Builtin.Unit public using (⊤; tt)
open import Agda.Builtin.Nat public using (Nat; zero; suc)
open import Agda.Builtin.Bool public using (Bool; false; true)
open import Agda.Builtin.Int public using (Int; pos; negsuc)

int-inductor : ∀ {v} (C : Int → Set v) →
  ((n : Nat) → C (pos n)) → ((n : Nat) → C (negsuc n)) → (x : Int) → C x
int-inductor C p q (pos n) = p n
int-inductor C p q (negsuc n) = q n

nat-inductor : ∀ {v} (C : Nat → Set v) →
  C zero → ((n : Nat) → C n → C (suc n)) → (x : Nat) → C x
nat-inductor C z s zero = z
nat-inductor C z s (suc n) = s n (nat-inductor C z s n)

holds : Bool → Set
holds false = Empty
holds true = ⊤

branch : ∀ {A : Set} → Bool → A → A → A
branch false t f = f
branch true t f = t

bool-inductor : ∀ {v} (C : Bool → Set v) → C false → C true → (b : Bool) → C b
bool-inductor C f t false = f
bool-inductor C f t true = t
