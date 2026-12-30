{-# OPTIONS --safe --without-K #-}

-- Collect the literals and constructor depth of the same program.
-- Both guide search only. A blocked symbolic computation is never
-- evidence for acceptance or rejection.
open import Foundation
open import Data.Dickson using (Fin; first; more)
open import Inference.Program.Syntax

module Inference.Program.Literals {m : ℕ} (D : Language.Program (Fin m)) where

open Language (Fin m)
import Evidence.Matrix as M
open import Inference.Comparison using (maximum)
open import Inference.Program.Patterns using (depth)

private
  Collect = List ℤ × ℕ → List ℤ × ℕ

  head : Pattern → List ℤ → List ℤ
  head (number i) xs with M.present i xs
  ... | yes _ = xs
  ... | no _ = i ∷ xs
  head (ordered _ _ p q) xs = head p (head q xs)
  head (tag _ p) xs = head p xs
  head (annotated _ p) xs = head p xs
  head _ xs = xs

  inspect : Pattern → Collect
  inspect p (xs , n) = head p xs , maximum (depth p) n

  mutual
    term : Term → Collect
    term (put _ x y) = term x ∘ term y
    term (inject _ _ x) = term x
    term (grow _ _ _ x) = term x
    term (lam _ b) = term b
    term (app x y) = term x ∘ term y
    term (let-in x y) = term x ∘ term y
    term (invoke _ xs) = terms xs
    term (match x bs) = term x ∘ rows bs
    term _ = id

    terms : List Term → Collect
    terms [] = id
    terms (x ∷ xs) = term x ∘ terms xs

    rows : Rows → Collect
    rows end = id
    rows (arm p gs t bs) = inspect p ∘ (tests gs ∘ (term t ∘ rows bs))

    tests : Tests → Collect
    tests done = id
    tests (check p x gs) = inspect p ∘ (term x ∘ tests gs)

  group : ∀ {n} → (Fin n → Fin m) → Collect
  group {zero} f = id
  group {suc _} f = term (code (D (f first))) ∘ group (f ∘ more)

  tests-of : Term → Term → Term → List ℤ × ℕ
  tests-of l r z = term l (term r (term z (group id ([] , 0))))

support : Term → Term → Term → List ℤ
support l r z = fst (tests-of l r z)

-- Two layers also let counterexample search distinguish a singleton
-- from a longer list when only the outer constructor was tested.
layers : Term → Term → Term → ℕ
layers l r z = maximum 2 (snd (tests-of l r z))
