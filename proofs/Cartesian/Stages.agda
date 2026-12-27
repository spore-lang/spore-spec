{-# OPTIONS --safe --without-K #-}

-- Any finite collection of monotone flags can advance a diagram
-- along the natural numbers, including several steps in a single map.
module Cartesian.Stages where

open import Foundation
open import Cartesian.Descent using (Graph)
open import Cartesian.Free using (module Paths)
open import Cartesian.Directed using (Chart)
open import Cartesian.Transition using (Phase; state; advance; _≤_)
open import Cartesian.Uniform using (World; _⇒_)
open import PathRules using (Rules)

data Next : ℕ → ℕ → Set where
  tick : ∀ {n} → Next n (suc n)

stages : Graph lzero
Graph.Vertex stages = ℕ
Graph.Edge stages = Next

open Paths stages

private
  variable
    n m : ℕ
    X : Set

  pred : ℕ → ℕ
  pred zero = zero
  pred (suc n) = n

  lower : Walk m n → Walk (pred m) (pred n)
  lower stop = stop
  lower {zero} (tick ▹ p) = lower p
  lower {suc m} (tick ▹ p) = tick ▹ lower p

  positive : Walk (suc n) zero → ⊥
  positive (tick ▹ p) = positive p

  strictly : Walk (suc n) n → ⊥
  strictly {zero} p = positive p
  strictly {suc n} p = strictly {n} (lower p)

  closed : (n : ℕ) (q : n ≡ n) → refl ≡ q
  closed zero q = recover _ q
    where
      P : ∀ m → zero ≡ m → Set
      P zero p = refl ≡ p
      P (suc m) _ = ⊤
      recover : ∀ m (p : zero ≡ m) → P m p
      recover _ refl = refl
  closed (suc n) q = trans (cong (cong suc) (closed n (cong pred q))) (recover _ q)
    where
      P : ∀ m → suc n ≡ m → Set
      P zero _ = ⊤
      P (suc m) p = cong suc (cong pred p) ≡ p
      recover : ∀ m (p : suc n ≡ m) → P m p
      recover _ refl = refl

  at-stop : (q : Walk m n) (e : m ≡ n) → subst (Walk m) e stop ≡ q
  at-stop {m} stop e = cong (λ p → subst (Walk m) p stop) (sym (closed m e))
  at-stop (tick ▹ p) refl = abort (strictly p)

  unique : (p q : Walk m n) → p ≡ q
  unique stop q = at-stop q refl
  unique (tick ▹ p) stop = abort (strictly p)
  unique (tick ▹ p) (tick ▹ q) = cong (tick ▹_) (unique p q)

  raise : Walk m n → Walk (suc m) (suc n)
  raise stop = stop
  raise (tick ▹ p) = tick ▹ raise p

  add : Bool → ℕ → ℕ
  add false = id
  add true = suc

  include : ∀ {b c} → b ≤ c → Walk m n → Walk (add b m) (add c n)
  include {b = false} {false} _ p = p
  include {b = false} {true} _ p = tick ▹ raise p
  include {b = true} {false} ()
  include {b = true} {true} _ p = raise p

score : List (Phase X) → World X → ℕ
score [] w = zero
score (u ∷ us) w = add (state u w) (score us w)

path : ∀ (us : List (Phase X)) {w v} → w ⇒ v → Walk (score us w) (score us v)
path [] f = stop
path (u ∷ us) {w} {v} f = include {b = state u w} {state u v} (advance u f) (path us f)

count : Rules → List (Phase X) → Chart category X
count R us = chart R (score us) (path us) (λ _ → unique _ _) (λ _ _ → unique _ _)
