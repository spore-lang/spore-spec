{-# OPTIONS --safe --without-K #-}

-- The index of k or refl is itself a complete expression. A match
-- inside k(t) has one source application; a match whose two bodies
-- apply k has two. A tail call carries the index of its declared
-- result. Distinguish it from a direct application at that index.
module Inference.Program.Returns (Name : Set) where

open import Foundation
open import Inference.Program.Syntax
open Language Name

private
  variable
    p : Pattern
    gs : Tests
    bs : Rows
    x t : Term

data Action : Set where
  emit : Action
  recur : List Term → Action
  -- The checker stopped before it elaborated this call. Its position
  -- is known, but it cannot justify a transfer or a completed run.
  unread : Action

mutual
  data Shape : Term → Set where
    terminal : Action → Shape t
    binding : Shape t → Shape (let-in x t)
    split : Branches bs → Shape (match x bs)

  data Branches : Rows → Set where
    end′ : Branches end
    row : Shape t → Branches bs → Branches (arm p gs t bs)

pattern site = terminal emit
pattern again ts = terminal (recur ts)
pattern deferred = terminal unread

-- A direct query may use all of its tail positions. Source replay
-- instead provides a shape checked against the very same resolved term.
mutual
  all : ∀ t → Shape t
  all (let-in x t) = binding (all t)
  all (match x bs) = split (rows bs)
  all _ = site

  rows : ∀ bs → Branches bs
  rows end = end′
  rows (arm _ _ t bs) = row (all t) (rows bs)

Label = List ℕ × Action × Term

mutual
  labels : List ℕ → Shape t → List Label
  labels {t} path (terminal action) = (path , action , t) ∷ []
  labels path (binding s) = labels path s
  labels path (split ss) = indices path 0 ss

  indices : List ℕ → ℕ → Branches bs → List Label
  indices path i end′ = []
  indices path i (row s ss) = labels (path ++ (i ∷ [])) s ++ indices path (suc i) ss
