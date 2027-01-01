{-# OPTIONS --safe --without-K #-}

-- These are the arguments, results and questions a client can see.
-- No program or body is needed to build a question, suspend a call
-- or prepare two observations of the same term.
module Inference.Program.HeadSyntax (Name : Set) where

open import Foundation
open import Inference.Program.Syntax
open Language Name

mutual
  data Head : Set where
    scalar : Value → Head
    record′ : Pair → Arg → Arg → Head
    case′ : Side → Arg → Head
    function : Term → List Arg → Head

  data Arg : Set where
    now : Head → Arg
    delay : Term → List Arg → Arg

Bindings = List Arg

data Outcome : Set where
  reject : Outcome
  accept : Bindings → Outcome

extend : Bindings → Outcome → Outcome
extend _ reject = reject
extend xs (accept ys) = accept (xs ++ ys)

literal : Bool → Outcome
literal true = accept []
literal false = reject

record Retry : Set where
  constructor restart
  field
    subject : Arg
    outer : Bindings
    rest : Rows

-- An open observer can retry a suspended subject. The semantic head
-- rules below require a returned value at each ordinary retry.
pattern retry v ρ bs = restart (now v) ρ bs

data Request : Set where
  force : Arg → Request
  apply : Head → Arg → Request
  select : Retry → Request
  guards : Retry → Tests → Term → Bindings → Request

run : Term → Bindings → Request
run t ρ = force (delay t ρ)

choose : Retry → Tests → Term → Bindings → Outcome → Request
choose r gs t ρ reject = select r
choose r gs t ρ (accept xs) = guards r gs t (xs ++ ρ)

omitted? : ∀ p → Dec (p ≡ omitted)
omitted? omitted = yes refl
omitted? wild = no λ ()
omitted? bind = no λ ()
omitted? empty = no λ ()
omitted? (annotated _ _) = no λ ()
omitted? (number _) = no λ ()
omitted? (test _) = no λ ()
omitted? (tag _ _) = no λ ()
omitted? (ordered _ _ _ _) = no λ ()

next : ℕ → Outcome → ℕ
next i reject = suc i
next i (accept _) = i

-- Use the same event type for open and fully transparent evaluation.
-- Acquisition, discarded arguments and failed guards do not commit.
Event = (Name × Bool) ⊎ ℕ

-- Store the original bindings, even inside a closure. In particular
-- these inputs are identical for different implementations.
mutual
  from-value : Value → Head
  from-value (pack k x y) = record′ k (now (from-value x)) (now (from-value y))
  from-value (wrap s x) = case′ s (now (from-value x))
  from-value (closure t ρ) = function t (from-env ρ)
  from-value (other xs i) = scalar (other xs i)
  from-value (neutral i) = scalar (neutral i)
  from-value (lit x) = scalar (lit x)
  from-value (flag b) = scalar (flag b)
  from-value one = scalar one
  from-value none = scalar none
  from-value (global f) = scalar (global f)

  from-env : Env → Bindings
  from-env [] = []
  from-env (x ∷ xs) = now (from-value x) ∷ from-env xs

-- Eliminate aliases inside saved arguments without opening a body.
-- A non-variable suspension retains its entire environment. A variable
-- keeps only the binding it actually reads, even through a chain of lets.
module Aliases where
  variable? : (t : Term) → Choice (Σ ℕ λ i → t ≡ var i)
  variable? (var i) = hit (i , refl)
  variable? _ = miss

  resume : Term → Bindings → Arg
  resume t θ with variable? t
  ... | miss = delay t θ
  ... | hit (i , refl) with at i θ
  ...   | hit a = a
  ...   | miss = delay (var i) θ

  mutual
    head : Head → Head
    head (scalar v) = scalar v
    head (record′ k x y) = record′ k (argument x) (argument y)
    head (case′ s x) = case′ s (argument x)
    head (function t θ) = function t (environment θ)

    argument : Arg → Arg
    argument (now u) = now (head u)
    argument (delay t θ) = resume t (environment θ)

    environment : Bindings → Bindings
    environment [] = []
    environment (x ∷ xs) = argument x ∷ environment xs
