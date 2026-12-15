{-# OPTIONS --safe --without-K #-}

module Effects.Activation where

open import Foundation
open import Effects.Tree
open import Effects.Rows using (Route; route; send; compose; widen; widen-compose)

module Origin (Slot : Set) where
  data Source : Set where
    explicit : Source
    through : Slot → Source

-- An activation provides all targets, including the concrete default.
-- The closure stores only a source for each potential request. Supplying
-- a new activation does not retain any target from the previous call.
module Activate (S : Signature) (Slot : Set) where
  open Origin Slot public renaming (explicit to direct; through to parameter)

  record Env : Set where
    constructor env
    field
      local : Command S → ℕ
      caller : Slot → Command S → ℕ
  open Env

  mark : Set → Signature
  mark K = signature (K × Command S) (λ { (_ , q) → Reply S q })

  to : Env → Source → Command S → ℕ
  to ρ direct q = local ρ q
  to ρ (parameter s) q = caller ρ s q

  install : Env → (Command S → ℕ) → Env
  install ρ f = env f (caller ρ)

  route-at : Env → Route (mark Source) (mark ℕ)
  route-at ρ = route (λ { (s , q) → to ρ s q , q }) (λ { (_ , q) → refl })

  tag : (Command S → Source) → Route S (mark Source)
  tag choose = route (λ q → choose q , q) (λ _ → refl)

  callback : ∀ {i} (A : Set i) → Set i
  callback A = Tree (mark Source) A

  invoke : ∀ {i} {A : Set i} → Env → callback A → Tree (mark ℕ) A
  invoke ρ = widen (route-at ρ)

  inline : ∀ {i} {A : Set i} (ρ : Env) (choose : Command S → Source) (t : Tree S A) →
           invoke ρ (widen (tag choose) t) ≈ widen (compose (tag choose) (route-at ρ)) t
  inline ρ choose t = widen-compose (tag choose) (route-at ρ) t

  concrete : ∀ ρ f q → send (route-at (install ρ f)) (direct , q) ≡ (f q , q)
  concrete ρ f q = refl

  tunnel : ∀ {i} {A : Set i} (ρ : Env) (f : Command S → ℕ) (s : Slot) (q : Command S)
           (k : Reply S q → callback A) →
           invoke (install ρ f) (ask (parameter s , q) k) ≡
           ask (caller ρ s q , q) (λ r → invoke (install ρ f) (k r))
  tunnel ρ f s q k = refl

  -- The abstract first step crosses the local delimiter. A concrete
  -- request in the resumed suffix sees that same local delimiter.
  reinstall : ∀ {i} {A : Set i} (ρ : Env) (f : Command S → ℕ) (s : Slot) (p q : Command S)
              (k : Reply S p → Reply S q → callback A) →
              invoke (install ρ f) (ask (parameter s , p) λ r → ask (direct , q) (k r)) ≡
              ask (caller ρ s p , p) (λ r →
                ask (f q , q) (λ a → invoke (install ρ f) (k r a)))
  reinstall ρ f s p q k = refl

  later : ∀ {i} {A : Set i} (old current : Env) (s : Slot) (q : Command S)
          (k : Reply S q → callback A) →
          (invoke old (done (ask (parameter s , q) k)) >>= invoke current) ≡
          ask (caller current s q , q) (λ r → invoke current (k r))
  later old current s q k = refl
