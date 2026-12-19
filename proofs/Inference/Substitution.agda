{-# OPTIONS --safe --without-K #-}

module Inference.Substitution where

open import Foundation
open import Inference.Principal

private
  variable
    A B C : Type
    Γ Δ : List Type
    i : ℕ
    t u v : Term

-- Renaming preserves the separate namespace of an explicit via slot.
-- Substitution expands it to an ordinary application, since a replacement
-- for that slot need no longer be a variable.
raise : (ℕ → ℕ) → ℕ → ℕ
raise r zero = zero
raise r (suc n) = suc (r n)

rename : (ℕ → ℕ) → Term → Term
rename r (var n) = var (r n)
rename r (literal n) = literal n
rename r (type-at n) = type-at n
rename r (abstract-over A t) = abstract-over A (rename (raise r) t)
rename r (pair x y) = pair (rename r x) (rename r y)
rename r (call f x) = call (rename r f) (rename r x)
rename r (left t) = left (rename r t)
rename r (right t) = right (rename r t)
rename r F = F
rename r named = named
rename r (apply-to n) = apply-to n
rename r (applied-view n) = applied-view n
rename r (via n t) = via (r n) (rename r t)

Renaming : List Type → List Type → (ℕ → ℕ) → Set
Renaming Γ Δ r = ∀ {A i} → Lookup A i Γ → Lookup A (r i) Δ

under : ∀ {r} → Renaming Γ Δ r → Renaming (A ∷ Γ) (A ∷ Δ) (raise r)
under p first = first
under p (later i) = later (p i)

weakening : ∀ {r} → Renaming Γ Δ r → Γ ⊢ t ∶ A → Δ ⊢ rename r t ∶ A
weakening p (name i) = name (p i)
weakening p value = value
weakening p level = level
weakening p (lam b) = lam (weakening (under p) b)
weakening p (product l r) = product (weakening p l) (weakening p r)
weakening p (app f x) = app (weakening p f) (weakening p x)
weakening p (first-of t) = first-of (weakening p t)
weakening p (second-of t) = second-of (weakening p t)
weakening p constructor-at = constructor-at
weakening p family-member = family-member
weakening p applied = applied
weakening p specialized = specialized
weakening p (coerce i t) = coerce (p i) (weakening p t)

extend : (ℕ → Term) → ℕ → Term
extend σ zero = var zero
extend σ (suc n) = rename suc (σ n)

replace : (ℕ → Term) → Term → Term
replace σ (var n) = σ n
replace σ (literal n) = literal n
replace σ (type-at n) = type-at n
replace σ (abstract-over A t) = abstract-over A (replace (extend σ) t)
replace σ (pair x y) = pair (replace σ x) (replace σ y)
replace σ (call f x) = call (replace σ f) (replace σ x)
replace σ (left t) = left (replace σ t)
replace σ (right t) = right (replace σ t)
replace σ F = F
replace σ named = named
replace σ (apply-to n) = apply-to n
replace σ (applied-view n) = applied-view n
replace σ (via n t) = call (σ n) (replace σ t)

Substitution : List Type → List Type → (ℕ → Term) → Set
Substitution Γ Δ σ = ∀ {A i} → Lookup A i Γ → Δ ⊢ σ i ∶ A

lift : ∀ {σ} → Substitution Γ Δ σ → Substitution (A ∷ Γ) (A ∷ Δ) (extend σ)
lift p first = name first
lift p (later i) = weakening {r = suc} later (p i)

substitution : ∀ {σ} → Substitution Γ Δ σ → Γ ⊢ t ∶ A → Δ ⊢ replace σ t ∶ A
substitution p (name i) = p i
substitution p value = value
substitution p level = level
substitution p (lam b) = lam (substitution (lift p) b)
substitution p (product l r) = product (substitution p l) (substitution p r)
substitution p (app f x) = app (substitution p f) (substitution p x)
substitution p (first-of t) = first-of (substitution p t)
substitution p (second-of t) = second-of (substitution p t)
substitution p constructor-at = constructor-at
substitution p family-member = family-member
substitution p applied = applied
substitution p specialized = specialized
substitution p (coerce i t) = app (p i) (substitution p t)

one : Term → ℕ → Term
one t zero = t
one t (suc n) = var n

instantiate : Γ ⊢ t ∶ A → Substitution (A ∷ Γ) Γ (one t)
instantiate p first = p
instantiate p (later i) = name i

-- Only previously checked definitions may unfold. The reduction
-- relation has no typing premises. Crossing a binder weakens the
-- definitions and introduces no equation for the bound variable.
Definitions : Set₁
Definitions = ℕ → Term → Set

Checked : List Type → Definitions → Set
Checked Γ δ = ∀ {A i t} → Lookup A i Γ → δ i t → Γ ⊢ t ∶ A

data Shift (δ : Definitions) : Definitions where
  old : δ i t → Shift δ (suc i) (rename suc t)

shift : ∀ {δ} → Checked Γ δ → Checked (A ∷ Γ) (Shift δ)
shift d (later i) (old eq) = weakening {r = suc} later (d i eq)

infix 3 _⊩_↝_
data _⊩_↝_ (δ : Definitions) : Term → Term → Set where
  beta : δ ⊩ call (abstract-over A t) u ↝ replace (one u) t
  delta : δ i t → δ ⊩ var i ↝ t
  project₁ : δ ⊩ left (pair t u) ↝ t
  project₂ : δ ⊩ right (pair t u) ↝ u
  expand : δ ⊩ via i t ↝ call (var i) t
  body : Shift δ ⊩ t ↝ u → δ ⊩ abstract-over A t ↝ abstract-over A u
  operand : δ ⊩ t ↝ u → δ ⊩ call v t ↝ call v u
  operator : δ ⊩ t ↝ u → δ ⊩ call t v ↝ call u v
  component₁ : δ ⊩ t ↝ u → δ ⊩ pair t v ↝ pair u v
  component₂ : δ ⊩ t ↝ u → δ ⊩ pair v t ↝ pair v u
  inside₁ : δ ⊩ t ↝ u → δ ⊩ left t ↝ left u
  inside₂ : δ ⊩ t ↝ u → δ ⊩ right t ↝ right u

preservation : ∀ {δ} → Checked Γ δ → Γ ⊢ t ∶ A → δ ⊩ t ↝ u → Γ ⊢ u ∶ A
preservation d (app (lam b) x) beta = substitution (instantiate x) b
preservation d (name i) (delta eq) = d i eq
preservation d (first-of (product x y)) project₁ = x
preservation d (second-of (product x y)) project₂ = y
preservation d (coerce i t) expand = app (name i) t
preservation d (lam b) (body s) = lam (preservation (shift d) b s)
preservation d (app f x) (operand s) = app f (preservation d x s)
preservation d (app f x) (operator s) = app (preservation d f s) x
preservation d (product l r) (component₁ s) = product (preservation d l s) r
preservation d (product l r) (component₂ s) = product l (preservation d r s)
preservation d (first-of t) (inside₁ s) = first-of (preservation d t s)
preservation d (second-of t) (inside₂ s) = second-of (preservation d t s)

data Steps (δ : Definitions) : Term → Term → Set where
  done : Steps δ t t
  step : δ ⊩ t ↝ u → Steps δ u v → Steps δ t v

preserves-type : ∀ {δ} → Checked Γ δ → Γ ⊢ t ∶ A → Steps δ t u → Γ ⊢ u ∶ A
preserves-type d p done = p
preserves-type d p (step h s) = preserves-type d (preservation d p h) s

-- A declaration and its occurrences in the body of a lambda are tied
-- to the same lexical definition, even after the context has grown.
data Top (v : Term) : Definitions where
  definition : Top v zero (rename suc v)

registered : Γ ⊢ v ∶ A → Checked (A ∷ Γ) (Top v)
registered p first definition = weakening {r = suc} later p

capture-free : (Top (var zero)) ⊩ abstract-over A (var 1) ↝ abstract-over A (var 2)
capture-free = body (delta (old definition))
