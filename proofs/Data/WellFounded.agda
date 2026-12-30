{-# OPTIONS --safe --without-K #-}

module Data.WellFounded where

open import Foundation
open import Arithmetic.Natural using (_<_; _≤_; ≤-refl; ≤-trans; unrise)
open import Task.Tree using (Signature; Tree)
open import Purity.Partial using (Machine; Step; halt; tick; send; module Termination)

private
  variable
    i j r s : Level
    A : Set i
    B : Set j
    R : A → A → Set r
    S : B → B → Set s

data Acc {i r} {A : Set i} (R : A → A → Set r) (x : A) : Set (i ⊔ r) where
  below : ((y : A) → R y x → Acc R y) → Acc R x

WF : (A → A → Set r) → Set _
WF R = ∀ x → Acc R x

fold : {C : A → Set j} → ((x : A) → ((y : A) → R y x → C y) → C x) →
       (x : A) → Acc R x → C x
fold step x (below smaller) = step x (λ y p → fold step y (smaller y p))

descend : {x y : A} → Acc R x → R y x → Acc R y
descend (below f) p = f _ p

no-chain : (xs : ℕ → A) → Acc R (xs 0) → (∀ n → R (xs (suc n)) (xs n)) → ⊥
no-chain xs (below f) edges =
  no-chain (λ n → xs (suc n)) (f (xs 1) (edges 0)) (λ n → edges (suc n))

module Measure (measure : A → B) (decreases : ∀ {x y} → R x y → S (measure x) (measure y)) where
  lift : (x : A) → Acc S (measure x) → Acc R x
  lift x (below f) = below (λ y p → lift y (f (measure y) (decreases p)))

  sound : WF S → WF R
  sound wf x = lift x (wf (measure x))

natural : WF _<_
natural n = bounded n n (≤-refl n)
  where
  bounded : (k n : ℕ) → n ≤ k → Acc _<_ n
  bounded zero n p = below λ y lt → impossible (≤-trans lt p)
    where
    impossible : ∀ {y} → suc y ≤ 0 → Acc _<_ y
    impossible ()
  bounded (suc k) n p = below λ y lt → bounded k y (unrise (≤-trans lt p))

-- Lexicographic descent permits increasing every component after the
-- first strict decrease. This construction iterates to arbitrary tuples.
data Lex {i j r s} {A : Set i} {B : Set j}
         (R : A → A → Set r) (S : B → B → Set s) :
         A × B → A × B → Set (i ⊔ j ⊔ r ⊔ s) where
  first : ∀ {a a′ b b′} → R a a′ → Lex R S (a , b) (a′ , b′)
  later : ∀ {a b b′} → S b b′ → Lex R S (a , b) (a , b′)

-- Inspect the relation before specializing either endpoint. This
-- avoids assuming that the pair constructor is injective on paths.
private
  cases : ∀ {p q} → Lex R S p q →
    R (fst p) (fst q) ⊎ ((fst p ≡ fst q) × S (snd p) (snd q))
  cases (first h) = inl h
  cases (later h) = inr (refl , h)

lex : WF R → WF S → WF (Lex R S)
lex {R = R} {S = S} left right (a , b) = outer a (left a) b
  where
  outer : ∀ a → Acc R a → ∀ b → Acc (Lex R S) (a , b)
  outer a (below f) b = inner b (right b)
    where
    inner : ∀ b → Acc S b → Acc (Lex R S) (a , b)
    inner b (below g) = below go
      where
      go : ∀ z → Lex R S z (a , b) → Acc (Lex R S) z
      go (a′ , b′) h with cases h
      ... | inl p = outer a′ (f a′ p) b′
      ... | inr (refl , p) = inner b′ (g b′ p)

-- This covers every transition, including higher-order return paths and
-- every resumption, irrespective of whether the host actually replies.
module Certify {k i r} {X : Set k} {A : Set i} {S : Signature}
               (m : Machine S A X) (R : X → X → Set r) where
  open Termination m

  Descends : X → Step S A X → Set r
  Descends x (halt a) = Lift
    where
    record Lift : Set r where
  Descends x (tick y) = R y x
  Descends x (send c k) = ∀ u → R (k u) x

  certify : ((x : X) → Descends x (m x)) → (x : X) → Acc R x → Certificate x
  certify edges x (below f) = transition (m x) refl (edges x)
    where
    transition : (t : Step S A X) → m x ≡ t → Descends x t → Certificate x
    transition (halt a) eq _ = returns a eq
    transition (tick y) eq p = reduces y eq (certify edges y (f y p))
    transition (send c k) eq p =
      interacts c k eq (λ u → certify edges (k u) (f (k u) (p u)))

  tree : WF R → ((x : X) → Descends x (m x)) → X → Tree S A
  tree wf edges x = interpret (certify edges x (wf x))
