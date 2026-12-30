{-# OPTIONS --safe --without-K #-}

-- A search heuristic only. Omitting a test leaves a blocked computation.
-- It cannot produce a spurious branch failure.
open import Foundation
open import Data.Dickson using (Fin; first; more)
open import Inference.Program.Syntax

module Inference.Program.Literals {m : ℕ} (D : Language.Program (Fin m)) where

open Language (Fin m)
import Evidence.Matrix as M

private
  Collect = List ℤ → List ℤ

  head : Pattern → Collect
  head (number i) xs with M.present i xs
  ... | yes _ = xs
  ... | no _ = i ∷ xs
  head (ordered _ _ p q) xs = head p (head q xs)
  head (tag _ p) xs = head p xs
  head (annotated _ p) xs = head p xs
  head _ xs = xs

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
    rows (arm p gs t bs) = head p ∘ (tests gs ∘ (term t ∘ rows bs))

    tests : Tests → Collect
    tests done = id
    tests (check p x gs) = head p ∘ (term x ∘ tests gs)

  group : ∀ {n} → (Fin n → Fin m) → Collect
  group {zero} f = id
  group {suc _} f = term (code (D (f first))) ∘ group (f ∘ more)

support : Term → Term → Term → List ℤ
support l r z = term l (term r (term z (group id [])))
