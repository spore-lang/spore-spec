{-# OPTIONS --safe --without-K #-}

-- One reader for dependent field expressions in annotations, calls,
-- callback bodies, lets and results. Each scope separates the formal
-- prefix from variables captured in the enclosing scope.
module Inference.Program.SourceOperands where

open import Foundation
open import Data.Dickson using (Fin)
open import Inference.Program.Syntax using (module Language)
open Language (Fin 0) using (Term)
open import Evidence.Decision using (Choice; hit; miss)
open import Inference.Program.SourceTokens
import Inference.Program.Operands as O

record Request : Set where
  constructor call
  field
    data-args : List Term
    change : O.Change

-- Only the original fields and callbacks are available to
-- recursive inputs. Inline calls are numbered by source occurrence.
record Scope : Set where
  constructor scope
  field
    index : String
    fields saved functions : Words

module Lines (γ : Scope) (owner : String) (inline : Parser Request) where
  open Scope γ
  Line = O.Expr × List Request

  variable-at : String → Choice O.Expr
  variable-at x with position x fields
  ... | hit i = hit (O.arg i)
  ... | miss with position x saved
  ...   | hit i = hit (O.saved i)
  ...   | miss = miss

  mutual
    expression : ℕ → ℕ → Parser Line
    expression zero _ = fail
    expression (suc k) n = do
      v ← pop
      see v (v ≟ owner) (position v functions)
      where
      see : String → Bool → Choice ℕ → Parser Line
      see _ true _ = do
        r ← inline
        return (O.saved n , r ∷ [])
      see _ false (hit i) = do
        expect "("
        expect index
        xs , rs ← more k n
        return (O.use i xs , rs)
      see v false miss = do
        t ← given (variable-at v)
        return (t , [])

    more : ℕ → ℕ → Parser (List O.Expr × List Request)
    more zero _ = fail
    more (suc k) n = pop >>= next
      where
      after-comma : Bool → Parser (List O.Expr × List Request)
      after-comma true = expect ")" >> return ([] , [])
      after-comma false = do
        t , rs ← expression k n
        xs , us ← more k (n + length rs)
        return (t ∷ xs , rs ++ us)

      next : String → Parser (List O.Expr × List Request)
      next ")" = return ([] , [])
      next "," = ahead ")" >>= after-comma
      next _ = fail

  line : ℕ → Parser Line
  line k = expression k (length saved)

plain : Scope → ℕ → Parser O.Expr
plain γ k = do
  t , [] ← Lines.line γ "" fail k where _ → fail
  return t

-- A family application uses the stated leading index and an ordered
-- spine in that scope. It cannot introduce a recursive call.
indices : Scope → ℕ → Parser (List O.Expr)
indices γ k = do
  expect "("
  expect (Scope.index γ)
  xs , [] ← Lines.more γ "" fail k 0 where _ → fail
  return xs

agree : List O.Expr → List O.Expr → Parser ⊤
agree xs ys with O.agree xs ys
... | yes _ = return tt
... | no _ = fail
