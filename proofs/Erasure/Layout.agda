{-# OPTIONS --safe --without-K #-}

module Erasure.Layout where

open import Foundation
open import Task.Tree

-- A telescope is used for both parameter groups and record layouts.
-- Only the retain constructor introduces a readable runtime location.
data Layout : Level → Level → Setω where
  empty  : Layout lzero lzero
  retain : ∀ {i j k} → Layout i j → Set k → Layout (i ⊔ k) (j ⊔ k)
  erase  : ∀ {i j k} → Layout i j → Set k → Layout (i ⊔ k) j

private
  variable
    i j k ℓ : Level
    Γ : Layout i j
    A : Set k
    B : Set ℓ
    S : Signature

Full : Layout i j → Set i
Full empty = ⊤
Full (retain Γ A) = Full Γ × A
Full (erase Γ A) = Full Γ × A

Kept : Layout i j → Set j
Kept empty = ⊤
Kept (retain Γ A) = Kept Γ × A
Kept (erase Γ A) = Kept Γ

compact : (Γ : Layout i j) → Full Γ → Kept Γ
compact empty _ = tt
compact (retain Γ A) (ρ , a) = compact Γ ρ , a
compact (erase Γ A) (ρ , a) = compact Γ ρ

data Read : ∀ {i j k} → Layout i j → Set k → Setω where
  newest : Read (retain Γ A) A
  older : Read Γ A → Read (retain Γ B) A
  skip : Read Γ A → Read (erase Γ B) A

lookup : Read Γ A → Full Γ → A
lookup newest = snd
lookup (older p) = lookup p ∘ fst
lookup (skip p) = lookup p ∘ fst

load : Read Γ A → Kept Γ → A
load newest = snd
load (older p) = load p ∘ fst
load (skip p) = load p

read-commutes : (p : Read Γ A) (ρ : Full Γ) → lookup p ρ ≡ load p (compact Γ ρ)
read-commutes newest ρ = refl
read-commutes (older p) (ρ , _) = read-commutes p ρ
read-commutes (skip p) (ρ , _) = read-commutes p ρ

-- A pure static computation may use the full context. Every expression
-- which can issue a request must instead be checked with Read.
data Expr : ∀ {i j k} → Layout i j → Signature → Set k → Setω where
  constant : A → Expr Γ S A
  variable′ : Read Γ A → Expr Γ S A
  apply : Expr Γ S A → (A → Tree S B) → Expr Γ S B
  keep : Expr Γ S A → Expr (retain Γ A) S B → Expr Γ S B
  strict : Expr Γ S A → Expr (erase Γ A) S B → Expr Γ S B
  logical : (Full Γ → A) → Expr (erase Γ A) S B → Expr Γ S B
  impossible : (Full Γ → ⊥) → Expr Γ S B

meaning : Expr Γ S A → Full Γ → Tree S A
meaning (constant x) ρ = done x
meaning (variable′ p) ρ = done (lookup p ρ)
meaning (apply x f) ρ = meaning x ρ >>= f
meaning (keep x b) ρ = meaning x ρ >>= λ a → meaning b (ρ , a)
meaning (strict x b) ρ = meaning x ρ >>= λ a → meaning b (ρ , a)
meaning (logical f b) ρ = meaning b (ρ , f ρ)
meaning (impossible p) ρ = abort (p ρ)

-- A target expression sees only the compact layout. The impossible
-- branch is represented by a separate invalid state. The simulation
-- excludes it for every source environment, including under requests.
data Result (A : Set k) : Set k where
  ok : A → Result A
  invalid : Result A

lift : Tree S A → Tree S (Result A)
lift x = x >>= λ a → done (ok a)

continue : (A → Tree S (Result B)) → Result A → Tree S (Result B)
continue f invalid = done invalid
continue f (ok a) = f a

compile : Expr Γ S A → Kept Γ → Tree S (Result A)
compile (constant x) σ = done (ok x)
compile (variable′ p) σ = done (ok (load p σ))
compile (apply x f) σ = compile x σ >>= continue (lift ∘ f)
compile (keep x b) σ = compile x σ >>= continue (λ a → compile b (σ , a))
compile (strict x b) σ = compile x σ >>= continue (λ _ → compile b σ)
compile (logical f b) σ = compile b σ
compile (impossible p) σ = done invalid

Valid : A → Result A → Set _
Valid a r = ok a ≡ r

lifted : (t : Tree S A) → Rel Valid t (lift t)
lifted (done a) = result refl
lifted (ask q k) = step q λ r → lifted (k r)

bind-valid : {x : Tree S A} {y : Tree S (Result A)}
             (f : A → Tree S B) (g : A → Tree S (Result B)) →
             Rel Valid x y → ((a : A) → Rel Valid (f a) (g a)) →
             Rel Valid (x >>= f) (y >>= continue g)
bind-valid f g p h = bind-rel {f = f} {g = continue g} p λ { {a} refl → h a }

simulate : (x : Expr Γ S A) (ρ : Full Γ) →
           Rel Valid (meaning x ρ) (compile x (compact Γ ρ))
simulate (constant a) ρ = result refl
simulate (variable′ p) ρ = result (cong ok (read-commutes p ρ))
simulate (apply x f) ρ = bind-valid f (lift ∘ f) (simulate x ρ) λ a → lifted (f a)
simulate {Γ = Γ} (keep x b) ρ =
  bind-valid (λ a → meaning b (ρ , a)) (λ a → compile b (compact Γ ρ , a))
             (simulate x ρ) λ a → simulate b (ρ , a)
simulate {Γ = Γ} (strict x b) ρ =
  bind-valid (λ a → meaning b (ρ , a)) (λ _ → compile b (compact Γ ρ))
             (simulate x ρ) λ a → simulate b (ρ , a)
simulate (logical f b) ρ = simulate b (ρ , f ρ)
simulate (impossible p) ρ = abort (p ρ)

safe : (x : Expr Γ ∅ A) (ρ : Full Γ) →
       ok (run (meaning x ρ)) ≡ run (compile x (compact Γ ρ))
safe {Γ = Γ} x ρ with meaning x ρ | compile x (compact Γ ρ) | simulate x ρ
... | done a | done b | result p = p

-- Pointwise statement for a closure or an independently compiled method.
-- The erased formal need not be reconstructible, even at a higher level.
callback : (body : Expr (erase Γ B) S A) (ρ : Full Γ) (b : B) →
           Rel Valid (meaning body (ρ , b)) (compile body (compact Γ ρ))
callback body ρ b = simulate body (ρ , b)
