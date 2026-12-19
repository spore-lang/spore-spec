{-# OPTIONS --safe --without-K #-}

module Data.FinitePowers where

open import Foundation
open import Arithmetic.Natural

private
  variable
    A : Set

-- Avoid assuming decidable equality or an infinite pigeonhole principle.
-- Searching beyond the first occurrence of the head either finds another
-- occurrence, stops, or recurses in the strictly shorter list.
module Repeat {A : Set} (f : ℕ → A) where
  Collision : Set
  Collision = Σ ℕ λ i → Σ ℕ λ j → (i < j) × (f i ≡ f j)

  Exit : (ℕ → Set) → ℕ → Set
  Exit stop start = Σ ℕ λ k → (start ≤ k) × stop k

  search : (xs : List A) (start : ℕ) (stop : ℕ → Set) →
           (∀ n → At (f n) xs ⊎ stop n) → Collision ⊎ Exit stop start
  search [] start stop covers with covers start
  ... | inl ()
  ... | inr p = inr (start , ≤-refl start , p)
  search (x ∷ xs) start stop covers = first (search xs start hit skip)
    where
    hit : ℕ → Set
    hit n = stop n ⊎ (f n ≡ x)

    skip : ∀ n → At (f n) xs ⊎ hit n
    skip n with covers n
    ... | inl here = inr (inr refl)
    ... | inl (there p) = inl p
    ... | inr p = inr (inl p)

    first : Collision ⊎ Exit hit start → Collision ⊎ Exit stop start
    first (inl p) = inl p
    first (inr (i , le , inl p)) = inr (i , le , p)
    first (inr (i , le , inr eq)) with search xs (suc i) hit skip
    ... | inl p = inl p
    ... | inr (j , lt , inl p) = inr (j , ≤-trans (≤-step le) lt , p)
    ... | inr (j , lt , inr eq′) = inl (i , j , lt , trans eq (sym eq′))

  repeated : (xs : List A) → (∀ n → At (f n) xs) → Collision
  repeated xs covers with search xs 0 (λ _ → ⊥) (λ i → inl (covers i))
  ... | inl p = p
  ... | inr (_ , _ , ())

module Powers {A : Set} (_∙_ : A → A → A)
              (assoc : ∀ x y z → (x ∙ y) ∙ z ≡ x ∙ (y ∙ z)) (a : A) where
  -- The zeroth index represents the first positive power. An empty
  -- call path must never enter the closure as a fictitious loop.
  power : ℕ → A
  power zero = a
  power (suc i) = a ∙ power i

  add : ∀ i j → power i ∙ power j ≡ power (suc (i + j))
  add zero j = refl
  add (suc i) j = trans (assoc a (power i) (power j)) (cong (a ∙_) (add i j))

  stable : ∀ {i k b} → i ≤ k → power i ∙ power b ≡ power i → power k ∙ power b ≡ power k
  stable {i} {k} {b} p eq = subst (λ n → power n ∙ power b ≡ power n) total (grow d)
    where
    d = complement k i p
    total : d + i ≡ k
    total = trans (+-comm d i) (complete p)
    grow : ∀ n → power (n + i) ∙ power b ≡ power (n + i)
    grow zero = eq
    grow (suc n) = trans (assoc a _ _) (cong (a ∙_) (grow n))

  -- Find a multiple of b+1 at least as large as the start of the cycle.
  multiple : (b i : ℕ) → Σ ℕ λ k →
             (i ≤ k) × ((x : A) → x ∙ power b ≡ x → x ∙ power k ≡ x)
  multiple b zero = b , bottom , (λ _ p → p)
  multiple b (suc i) with multiple b i
  ... | k , p , fix = suc (k + b) , rise (≤-trans p (below-sum k b)) ,
    (λ x e → trans (cong (x ∙_) (sym (add k b)))
      (trans (sym (assoc x (power k) (power b)))
             (trans (cong (_∙ power b) (fix x e)) e)))

  from-cycle : ∀ {i j} → i < j → power i ≡ power j →
               Σ ℕ λ k → power k ∙ power k ≡ power k
  from-cycle {i} {j} lt e with multiple (complement j (suc i) lt) i
  ... | k , bound , fix = k , fix (power k) (stable {b = b} bound periodic)
    where
    b = complement j (suc i) lt
    periodic : power i ∙ power b ≡ power i
    periodic = trans (add i b) (trans (cong power (complete lt)) (sym e))

  idempotent : (xs : List A) → (∀ n → At (power n) xs) →
               Σ ℕ λ k → power k ∙ power k ≡ power k
  idempotent xs covers with Repeat.repeated power xs covers
  ... | i , j , lt , eq = from-cycle lt eq
