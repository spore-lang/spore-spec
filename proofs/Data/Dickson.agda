{-# OPTIONS --safe --without-K #-}

module Data.Dickson where

open import Foundation hiding (no)
open import Arithmetic.Natural
open import Data.WellFounded using (Acc; below; WF)

-- A constructive version of Dickson's lemma. Good R U certifies
-- accessibility of the tree of bad sequences in U. After choosing x,
-- exclude all y above x. No choice or infinite subsequence is assumed.
private
  variable
    A B : Set
    R : A → A → Set
    S : B → B → Set
    U V : A → Set

residual : (A → A → Set) → (A → Set) → A → A → Set
residual R U x y = U y × (¬ R x y)

data Good {A : Set} (R : A → A → Set) : (A → Set) → Set₁ where
  step : ∀ {U} → ((x : A) → U x → Good R (residual R U x)) → Good R U

restrict : (∀ {x} → V x → U x) → Good R U → Good R V
restrict sub (step f) = step λ x h →
  restrict (λ { (v , no) → sub v , no }) (f x (sub h))

union : Good R U → Good R V → Good R (λ x → U x ⊎ V x)
union {R = R} {U = U} (step f) = right
  where
  right : ∀ {V} → Good R V → Good R (λ x → U x ⊎ V x)
  right (step g) = step λ where
    x (inl u) → restrict (λ where (inl a , no) → inl (a , no)
                                  (inr b , _)  → inr b)
                         (union (f x u) (step g))
    x (inr v) → restrict (λ where (inl a , _)  → inl a
                                  (inr b , no) → inr (b , no))
                         (right (g x v))

pullback : (f : A → B) → (∀ {x y} → S (f x) (f y) → R x y) →
           (∀ {x} → U x → V (f x)) → Good S V → Good R U
pullback f mono sub (step next) = step λ x u →
  pullback f mono (λ { (h , no) → sub h , (λ p → no (mono p)) }) (next _ (sub u))

total : (A : Set) → A → Set
total A _ = ⊤

split : (n m : ℕ) → (m < n) ⊎ (n ≤ m)
split zero m = inr bottom
split (suc n) zero = inl (rise bottom)
split (suc n) (suc m) with split n m
... | inl p = inl (rise p)
... | inr p = inr (rise p)

module Head {A : Set} (R : A → A → Set) where
  product : ℕ × A → ℕ × A → Set
  product (m , x) (n , y) = (m ≤ n) × R x y

  fixed : ∀ {U} (n : ℕ) → Good R U → Good product (λ p → (fst p ≡ n) × U (snd p))
  fixed n (step f) = step λ where
    (.n , x) (refl , u) → restrict
      (λ { {(_ , y)} ((refl , v) , no) → refl , v , (λ p → no (≤-refl n , p)) })
      (fixed n (f x u))

  bounded-prefix : ∀ {U} (n : ℕ) → Good R U → Good product (λ p → (fst p < n) × U (snd p))
  bounded-prefix zero g = step λ where _ (() , _)
  bounded-prefix {U} (suc n) g = restrict trim (union (fixed n g) (bounded-prefix n g))
    where
    trim : ∀ {p : ℕ × A} → (fst p < suc n) × U (snd p) →
           ((fst p ≡ n) × U (snd p)) ⊎ ((fst p < n) × U (snd p))
    trim (rise h , u) with compare h
    ... | inl eq = inl (eq , u)
    ... | inr lt = inr (lt , u)

  -- A bad successor has either a bounded head or a bad tail.
  extend : ∀ {U} → Good R U → Good product (λ p → U (snd p))
  extend {U} (step f) = step λ (n , x) u →
    restrict (cut n x) (union (bounded-prefix n (step f)) (extend (f x u)))
    where
    cut : (n : ℕ) (x : A) {p : ℕ × A} → U (snd p) × (¬ product (n , x) p) →
          ((fst p < n) × U (snd p)) ⊎ residual R U x (snd p)
    cut n x {m , y} (v , no) with split n m
    ... | inl p = inl (p , v)
    ... | inr p = inr (v , λ h → no (p , h))

data Fin : ℕ → Set where
  first : ∀ {n} → Fin (suc n)
  more : ∀ {n} → Fin n → Fin (suc n)

Vector : ℕ → Set
Vector n = Fin n → ℕ

infix 4 _⊑_
_⊑_ : ∀ {n} → Vector n → Vector n → Set
x ⊑ y = ∀ i → x i ≤ y i

dickson : (n : ℕ) → Good _⊑_ (total (Vector n))
dickson zero = step λ x u → step λ { y (_ , no) → abort (no (λ ())) }
dickson (suc n) =
  pullback {S = Head.product (_⊑_ {n})} (λ x → x first , (λ i → x (more i)))
    (λ where (h , t) first → h
             (h , t) (more i) → t i)
    (λ _ → tt) (Head.extend _⊑_ (dickson n))

-- The transitive call relation is well founded when all of its edges
-- avoid the embedding relation. The recursive proof keeps every strict
-- descendant inside the residual support of all its ancestors.
accessible : {B : Set} {R S : B → B → Set} → (∀ {x y z} → S y x → S z y → S z x) →
             (∀ {x y} → S y x → ¬ R x y) → Good R (total B) → WF S
accessible {R = R} {S = S} compose bad good x = go good x tt (λ _ → tt)
  where
  go : ∀ {U} → Good R U → ∀ x → U x → (∀ {y} → S y x → U y) → Acc S x
  go (step f) x u all = below λ y edge →
    go (f x u) y (all edge , bad edge)
       (λ next → all (compose edge next) , bad (compose edge next))
