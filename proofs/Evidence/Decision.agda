{-# OPTIONS --safe --without-K #-}

module Evidence.Decision where

open import Foundation
open import Arithmetic.Natural using (predecessor)
open import Arithmetic.Primitive using (When; truth; intro)
open import Arithmetic.Integer using (ℤ; pos; neg; pos-inj; neg-inj)

private
  variable
    i j k : Level
    A : Set i
    B : Set j
    C : Set k

Subsingleton : Set i → Set i
Subsingleton X = (p q : X) → p ≡ q

-- Pattern bindings belong to the successful continuation alone. In
-- particular they are not part of the type of the failure continuation.
data Choice (X : Set i) : Set i where
  miss : Choice X
  hit  : X → Choice X

accepted : Choice A → Bool
accepted miss = false
accepted (hit _) = true

Witness : Choice A → Set
Witness p = When (accepted p)

extract : (p : Choice A) → Witness p → A
extract (hit x) _ = x

unique : (p : Choice A) → Subsingleton (Witness p)
unique miss ()
unique (hit x) tt tt = refl

then-match : Choice A → (A → Choice B) → Choice B
then-match miss f = miss
then-match (hit x) f = f x

-- Recover an indexed witness for every occurrence, including duplicates.
-- A failed search makes no claim about nonexistence.
gather : {P : A → Set j} → ((x : A) → Choice (P x)) → (xs : List A) →
  Choice (∀ {x} → At x xs → P x)
gather f [] = hit λ ()
gather f (x ∷ xs) = then-match (f x) λ p → then-match (gather f xs) λ ps →
  hit λ { here → p ; (there i) → ps i }

compose : (p : Choice A) (f : A → Choice B) (g : B → Choice C) →
          then-match (then-match p f) g ≡ then-match p (λ a → then-match (f a) g)
compose miss f g = refl
compose (hit a) f g = refl

-- A lexical injection specializes the original pattern, including its
-- bindings. The two judgments use exactly the same decision at every index.
module Specialize {i j k} {X : Set i} {Y : Set j}
                  (ι : Y → X) (B : X → Set k) (p : (x : X) → Choice (B x)) where
  on-child : (y : Y) → Choice (B (ι y))
  on-child y = p (ι y)

  specializes : (y : Y) → Witness (on-child y) ≡ Witness (p (ι y))
  specializes y = refl

  after : ∀ {ℓ} {Z : Set ℓ} (σ : Z → Y) (z : Z) (h : Witness (on-child (σ z))) →
          extract (on-child (σ z)) h ≡ extract (p ((ι ∘ σ) z)) h
  after σ z h = refl

  stable : ∀ {x y} (eq : x ≡ y) → subst (λ v → Choice (B v)) eq (p x) ≡ p y
  stable refl = refl

-- In an inductive step the actual constructor fields are passed to the
-- continuation. No equality decision for a field type is assumed.
cons : List A → Choice (A × List A)
cons [] = miss
cons (x ∷ xs) = hit (x , xs)

nonempty : (xs : List A) → Witness (cons xs) → A × List A
nonempty xs = extract (cons xs)

nat? : (m n : ℕ) → Dec (m ≡ n)
nat? zero zero = yes refl
nat? zero (suc n) = no λ ()
nat? (suc m) zero = no λ ()
nat? (suc m) (suc n) with nat? m n
... | yes e = yes (cong suc e)
... | no ne = no (ne ∘ cong predecessor)

integer? : (x y : ℤ) → Dec (x ≡ y)
integer? (pos m) (neg n) = no λ ()
integer? (neg m) (pos n) = no λ ()
integer? (pos m) (pos n) with nat? m n
... | yes e = yes (cong pos e)
... | no ne = no (ne ∘ pos-inj)
integer? (neg m) (neg n) with nat? m n
... | yes e = yes (cong neg e)
... | no ne = no (ne ∘ neg-inj)

literal : (n x : ℤ) → Choice (x ≡ n)
literal n x with integer? x n
... | yes eq = hit eq
... | no _ = miss

literal-success : (n x : ℤ) → x ≡ n → Witness (literal n x)
literal-success n x eq with integer? x n
... | yes _ = tt
... | no ne = abort (ne eq)

literal-residual : (n x : ℤ) → ¬ Witness (literal n x) → ¬ (x ≡ n)
literal-residual n x h eq = h (literal-success n x eq)

literal-unique : (n x : ℤ) → Subsingleton (Witness (literal n x))
literal-unique n x = unique (literal n x)

-- The equality kept *inside* the chosen integer arm can also be shown
-- unique, separately, from decidability. No rule for arbitrary Id follows.
module Discrete = DecidableEquality

integer-paths : (x y : ℤ) → Subsingleton (x ≡ y)
integer-paths = Discrete.paths ℤ integer?
