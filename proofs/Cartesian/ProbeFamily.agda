{-# OPTIONS --safe --without-K #-}

-- A displayed family of probe types and its action on substitutions.
-- The pure application rule and the protected rule use this same action.
module Cartesian.ProbeFamily where

open import Foundation
open import Cartesian.Faces using (_·_; act-dim)
open import Cartesian.Uniform
open import Cartesian.Decision using (Decide)
open import Cartesian.Dependent using (Family; Fib; push)
open import Cartesian.ProbeTypes
open import PathRules using (Rules)

private
  variable
    i j : Level
    X Y J : Set

Result : (A : Code J i) → family A j → Value A → Set j
Result A (B , K) (x , a) = Σ (B x) λ b → ∀ α → K α x (a α) b

evaluate : (A : Code J i) (D : family A j) → Value (pi A D) → ∀ a → Result A D a
evaluate A D (f , k) (x , a) = f x , λ α → k α x (a α)

at-code : (P : X → J) → Code J i → Code X i
at-code P (Z , H) = Z , H ∘ P
at-family : (P : X → J) (A : Code J i) → family A j → family (at-code P A) j
at-family P A (B , K) = B , λ α → K (P α)

module Fibre {J i j} (A : Code J i) (D : family A j) where
  H = snd A
  K = snd D
  send : ∀ x b {α β} (p : α ≡ β) (a : H α x) → K α x a b → K β x (subst (λ γ → H γ x) p a) b
  send x b refl a z = z

module Restrict {J X Y i j} (A : Code J i) (D : family A j)
               (P : X → J) (Q : Y → J) (k : Y → X) (e : ∀ y → P (k y) ≡ Q y) where
  move-value : (C : Code J i) → Value (at-code P C) → Value (at-code Q C)
  move-value C (x , h) = x , λ y → subst (λ α → snd C α x) (e y) (h (k y))

  open Fibre A D public using (H; send)
  move-result : ∀ a → Result (at-code P A) (at-family P A D) a →
                      Result (at-code Q A) (at-family Q A D) (move-value A a)
  move-result (x , a) (b , z) = b , λ y → send x b (e y) (a (k y)) (z (k y))

module Display (R : Rules) {U} (eq : Decide U) {X i j}
               (A : Code (Model.Env R eq X) i) (D : family A j) where
  open Model R eq using (at-probe; sub-probe; module Realize)
  module Domain = Realize A using (object; local-code)
  module Next {w v} (f : w ⇒ v) =
    Restrict A D (at-probe w) (at-probe v) (λ ρ → ρ · ren f) (sub-probe f)

  returns : Family Domain.object j
  Fib returns w t = Result (Domain.local-code w) (at-family (at-probe w) A D)
  push returns f e {x} refl = Next.move-result f x

  product = Realize.object (pi A D)
  call : ∀ w t → El product w t → (x : El Domain.object w t) → Fib returns w t x
  call w t = evaluate (Domain.local-code w) (at-family (at-probe w) A D)

  private
    step : ∀ g {α β} (e : α ≡ β) (h : snd (pi A D) α g) x a →
      Fibre.send A D x (g x) e a (h x a) ≡
        subst (λ γ → snd (pi A D) γ g) e h x (subst (λ γ → snd A γ x) e a)
    step g refl h x a = refl

  natural-call : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u) g {x y}
            (p : res Domain.object f {t} e x ≡ y) →
    push returns f {t} e {x} {y} p (call w t g x) ≡ call v u (res product f {t} e g) y
  natural-call f e (g , h) {x , a} refl = cong (g x ,_) (PathRules.Derived.funext R λ ρ →
    step g (sub-probe f ρ) (h (ρ · ren f)) x (a (ρ · ren f)))
