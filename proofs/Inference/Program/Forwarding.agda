{-# OPTIONS --safe --without-K #-}

-- Compare two implementations within the same checked definition group.
-- A redirect sends each called name to its companion. The only permitted
-- simplification is the exact unary forwarding of a captured local.
open import Inference.Program.Syntax

module Inference.Program.Forwarding {Name : Set} (D : Language.Program Name) where

open import Foundation
open Language Name

record Action : Set where
  constructor redirect
  field
    target : Name → Name
    contract : Bool
open Action public

data Wrapper : Term → Set where
  keep : ∀ {t} → Wrapper t
  forward : ∀ i → Wrapper (app (var (suc i)) (var 0))

choose : Bool → ∀ t → Wrapper t
choose true (app (var (suc i)) (var zero)) = forward i
choose _ _ = keep

abstracted : ∀ {t} → Wrapper t → Ty → Term → Term
abstracted keep a u = lam a u
abstracted (forward i) a u = var i

module Image (π : Action) where
  to = target π

  mutual
    term : Term → Term
    term (var i) = var i
    term (integer i) = integer i
    term (bit b) = bit b
    term sole = sole
    term (nil a) = nil a
    term (put k t u) = put k (term t) (term u)
    term (inject s a t) = inject s a (term t)
    term (grow a i s t) = grow a i s (term t)
    term (lam a t) = abstracted (choose (contract π) t) a (term t)
    term (app l r) = app (term l) (term r)
    term (let-in x b) = let-in (term x) (term b)
    term (entry f) = entry (to f)
    term (invoke f xs) = invoke (to f) (terms xs)
    term (match x bs) = match (term x) (rows bs)

    terms : List Term → List Term
    terms [] = []
    terms (x ∷ xs) = term x ∷ terms xs

    rows : Rows → Rows
    rows end = end
    rows (arm p gs b bs) = arm p (tests gs) (term b) (rows bs)

    tests : Tests → Tests
    tests done = done
    tests (check p x gs) = check p (term x) (tests gs)

  -- This is a condition on *definitions*, not their outcomes. A claim
  -- about a pair of programs cannot be made by merely supplying a map.
  Implements : Set
  Implements = ∀ f → let d = D f in
    D (to f) ≡ define (input d) (rest-types d) (output-type d) (term (code d))

identity : Action
identity = redirect id false

open Image identity

mutual
  identical : ∀ t → term t ≡ t
  identical (var _) = refl
  identical (integer _) = refl
  identical (bit _) = refl
  identical sole = refl
  identical (nil _) = refl
  identical (put k t u) = cong₂ (put k) (identical t) (identical u)
  identical (inject s a t) = cong (inject s a) (identical t)
  identical (grow a i s t) = cong (grow a i s) (identical t)
  identical (lam a t) = cong (lam a) (identical t)
  identical (app x y) = cong₂ app (identical x) (identical y)
  identical (let-in x b) = cong₂ let-in (identical x) (identical b)
  identical (entry _) = refl
  identical (invoke f ts) = cong (invoke f) (same-terms ts)
  identical (match x bs) = cong₂ match (identical x) (same-rows bs)

  same-terms : ∀ ts → terms ts ≡ ts
  same-terms [] = refl
  same-terms (x ∷ xs) = cong₂ _∷_ (identical x) (same-terms xs)

  same-rows : ∀ bs → rows bs ≡ bs
  same-rows end = refl
  same-rows (arm p gs b bs) rewrite same-tests gs | identical b | same-rows bs = refl

  same-tests : ∀ gs → tests gs ≡ gs
  same-tests done = refl
  same-tests (check p x gs) = cong₂ (check p) (identical x) (same-tests gs)

unchanged : Implements
unchanged f = let d = D f in
  cong (define (input d) (rest-types d) (output-type d)) (sym (identical (code d)))
