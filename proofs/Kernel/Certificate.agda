{-# OPTIONS --safe --without-K #-}

module Kernel.Certificate where

open import Foundation
open import Arithmetic.Integer using (ℤ)
open import Arithmetic.Primitive using (When)
open import Arithmetic.Euclidean using (is-nonzero)
open import Evidence.Decision using (Choice; hit; miss; integer?)

-- A small independent checker for a proof-certificate fragment. It
-- consumes untrusted de Bruijn references and explicit constructors.
-- The caller never supplies a dependency mask or a trusted type for
-- the submitted proof. This is separate from the intrinsic Syntax.
infixr 6 _∧_
infixr 5 _⇒_

data Claim : Set where
  eq : ℤ → ℤ → Claim
  nz : ℤ → Claim
  _∧_ _⇒_ : Claim → Claim → Claim

Valid : Claim → Set
Valid (eq m n) = m ≡ n
Valid (nz y) = When (is-nonzero y)
Valid (A ∧ B) = Valid A × Valid B
Valid (A ⇒ B) = Valid A → Valid B

-- One-way recognition suffices here. An unrecognized conversion is
-- rejected. No identity test over proof objects is involved.
compare : (A B : Claim) → Choice (A ≡ B)
compare (eq m n) (eq x y) with integer? m x | integer? n y
... | yes p | yes q = hit (cong₂ eq p q)
... | _ | _ = miss
compare (nz x) (nz y) with integer? x y
... | yes p = hit (cong nz p)
... | no _ = miss
compare (A ∧ B) (C ∧ D) with compare A C | compare B D
... | hit p | hit q = hit (cong₂ _∧_ p q)
... | _ | _ = miss
compare (A ⇒ B) (C ⇒ D) with compare A C | compare B D
... | hit p | hit q = hit (cong₂ _⇒_ p q)
... | _ | _ = miss
compare _ _ = miss

data Raw : Set where
  hole : Raw
  local member : ℕ → Raw
  reflexive nonzero : ℤ → Raw
  first second : Raw → Raw
  pair apply compose : Raw → Raw → Raw
  intro : Claim → Raw → Raw

private
  variable
    A B : Claim
    Γ Δ : List Claim
    x y z : ℤ
    n : ℕ

data Index (A : Claim) : ℕ → List Claim → Set where
  this : Index A 0 (A ∷ Γ)
  next : Index A n Γ → Index A (suc n) (B ∷ Γ)

lookup : (Γ : List Claim) (n : ℕ) → Choice (Σ Claim λ A → Index A n Γ)
lookup [] _ = miss
lookup (A ∷ Γ) zero = hit (A , this)
lookup (_ ∷ Γ) (suc n) with lookup Γ n
... | miss = miss
... | hit (A , i) = hit (A , next i)

-- Δ is the exported table of explicit assumptions. Γ contains bound
-- variables. The two namespaces do not overlap, even below lambdas.
data Derivation (Δ : List Claim) : List Claim → Claim → Set where
  var : Index A n Γ → Derivation Δ Γ A
  trust : Index A n Δ → Derivation Δ Γ A
  reflᶻ : Derivation Δ Γ (eq x x)
  true-nz : is-nonzero x ≡ true → Derivation Δ Γ (nz x)
  fstᵈ : Derivation Δ Γ (A ∧ B) → Derivation Δ Γ A
  sndᵈ : Derivation Δ Γ (A ∧ B) → Derivation Δ Γ B
  pack : Derivation Δ Γ A → Derivation Δ Γ B → Derivation Δ Γ (A ∧ B)
  chain : Derivation Δ Γ (eq x y) → Derivation Δ Γ (eq y z) → Derivation Δ Γ (eq x z)
  lam : Derivation Δ (A ∷ Γ) B → Derivation Δ Γ (A ⇒ B)
  app : Derivation Δ Γ (A ⇒ B) → Derivation Δ Γ A → Derivation Δ Γ B

Inferred : List Claim → List Claim → Set
Inferred Δ Γ = Σ Claim (Derivation Δ Γ)

infer : (Δ Γ : List Claim) → Raw → Choice (Inferred Δ Γ)
infer Δ Γ hole = miss
infer Δ Γ (local n) with lookup Γ n
... | miss = miss
... | hit (A , i) = hit (A , var i)
infer Δ Γ (member n) with lookup Δ n
... | miss = miss
... | hit (A , i) = hit (A , trust i)
infer Δ Γ (reflexive x) = hit (eq x x , reflᶻ)
infer Δ Γ (nonzero x) with is-nonzero x in test
... | true = hit (nz x , true-nz test)
... | false = miss
infer Δ Γ (first t) with infer Δ Γ t
... | hit (A ∧ B , d) = hit (A , fstᵈ d)
... | _ = miss
infer Δ Γ (second t) with infer Δ Γ t
... | hit (A ∧ B , d) = hit (B , sndᵈ d)
... | _ = miss
infer Δ Γ (pair t u) with infer Δ Γ t | infer Δ Γ u
... | hit (A , d) | hit (B , e) = hit (A ∧ B , pack d e)
... | _ | _ = miss
infer Δ Γ (compose t u) with infer Δ Γ t | infer Δ Γ u
... | hit (eq x y , d) | hit (eq w z , e) with integer? y w
...   | yes refl = hit (eq x z , chain d e)
...   | no _ = miss
infer Δ Γ (compose t u) | _ | _ = miss
infer Δ Γ (intro A t) with infer Δ (A ∷ Γ) t
... | miss = miss
... | hit (B , d) = hit (A ⇒ B , lam d)
infer Δ Γ (apply t u) with infer Δ Γ t | infer Δ Γ u
... | hit (A ⇒ B , d) | hit (C , e) with compare A C
...   | hit refl = hit (B , app d e)
...   | miss = miss
infer Δ Γ (apply t u) | _ | _ = miss

check : (Δ Γ : List Claim) (A : Claim) → Raw → Choice (Derivation Δ Γ A)
check Δ Γ A t with infer Δ Γ t
... | miss = miss
... | hit (B , e) with compare A B
...   | hit refl = hit e
...   | miss = miss
