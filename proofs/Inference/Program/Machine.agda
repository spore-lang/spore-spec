{-# OPTIONS --safe --without-K #-}

-- A finite-control evaluator for the pure, resolved program. The
-- current row stores a separate retry point, never a copy of its
-- extended scope. A suspended test has no transition to that point.
open import Inference.Program.Syntax

module Inference.Program.Machine {Name : Set} (D : Language.Program Name) where

open import Foundation
open Language Name
open import Inference.Program.Match Name

record Retry : Set where
  constructor retry
  field
    subject : Value
    outer : Env
    index : ℕ
    rest : Rows
open Retry public

data Job : Set where
  run : Term → Env → Job
  return : Value → Job
  apply : Value → Value → Job
  select : Retry → Job
  guards : Retry → Tests → Term → Env → Job

data Frame : Set where
  fun : Term → Env → Frame
  arg : Value → Frame
  first : Pair → Term → Env → Frame
  second : Pair → Value → Frame
  side : Side → Frame
  let-body : Term → Env → Frame
  cases : Rows → Env → Frame
  guard : Retry → Pattern → Tests → Term → Env → Frame

Stack = List Frame

infix 4 _▷_
record State : Set where
  constructor _▷_
  field
    job : Job
    stack : Stack
open State public

-- A successful guard can bind more names. Its failure discards all
-- bindings from this row, even those made by earlier guards.
branch : Retry → Tests → Term → Env → Stack → Result → Choice State
branch r gs t ρ k (found xs) = hit (guards r gs t (xs ++ ρ) ▷ k)
branch r gs t ρ k failed = hit (select r ▷ k)
branch r gs t ρ k blocked = miss

step : State → Choice State
step (run (var i) ρ ▷ k) = then-match (at i ρ) λ x → hit (return x ▷ k)
step (run (integer i) ρ ▷ k) = hit (return (lit i) ▷ k)
step (run (bit b) ρ ▷ k) = hit (return (flag b) ▷ k)
step (run sole ρ ▷ k) = hit (return one ▷ k)
step (run (nil _) ρ ▷ k) = hit (return none ▷ k)
step (run (put c l r) ρ ▷ k) = hit (run l ρ ▷ first c r ρ ∷ k)
step (run (inject s _ t) ρ ▷ k) = hit (run t ρ ▷ side s ∷ k)
step (run (grow _ _ s t) ρ ▷ k) = hit (run t ρ ▷ side s ∷ k)
step (run (lam _ b) ρ ▷ k) = hit (return (closure b ρ) ▷ k)
step (run (app f a) ρ ▷ k) = hit (run f ρ ▷ fun a ρ ∷ k)
step (run (let-in t b) ρ ▷ k) = hit (run t ρ ▷ let-body b ρ ∷ k)
step (run (entry f) ρ ▷ k) = hit (return (global f) ▷ k)
step (run (invoke f xs) ρ ▷ k) = hit (run (apply-all (entry f) xs) ρ ▷ k)
step (run (match e bs) ρ ▷ k) = hit (run e ρ ▷ cases bs ρ ∷ k)
step (return v ▷ []) = miss
step (return v ▷ fun a ρ ∷ k) = hit (run a ρ ▷ arg v ∷ k)
step (return v ▷ arg f ∷ k) = hit (apply f v ▷ k)
step (return v ▷ first c t ρ ∷ k) = hit (run t ρ ▷ second c v ∷ k)
step (return v ▷ second c x ∷ k) = hit (return (pack c x v) ▷ k)
step (return v ▷ side c ∷ k) = hit (return (wrap c v) ▷ k)
step (return v ▷ let-body t ρ ∷ k) = hit (run t (v ∷ ρ) ▷ k)
step (return v ▷ cases bs ρ ∷ k) = hit (select (retry v ρ 0 bs) ▷ k)
step (return v ▷ guard r p gs b ρ ∷ k) = branch r gs b ρ k (probe p v)
step (apply (closure b ρ) a ▷ k) = hit (run b (a ∷ ρ) ▷ k)
step (apply (global f) a ▷ k) = hit (run (body (D f)) (a ∷ []) ▷ k)
step (apply _ _ ▷ _) = miss
step (select (retry _ _ _ end) ▷ _) = miss
step (select (retry v ρ i (arm p gs b bs)) ▷ k) =
  branch (retry v ρ (suc i) bs) gs b ρ k (probe p v)
step (guards r done t ρ ▷ k) = hit (run t ρ ▷ k)
step (guards r (check p e gs) t ρ ▷ k) = hit (run e ρ ▷ guard r p gs t ρ ∷ k)

infix 3 _↝_
data _↝_ : State → State → Set where
  stop : ∀ {s} → s ↝ s
  move : ∀ {s t u} → step s ≡ hit t → t ↝ u → s ↝ u

-- Determinism gives a common continuation to any two prefixes, even
-- if neither of them has reached data. No fuel or termination premise.
follow : ∀ {s t u} → s ↝ t → t ↝ u → s ↝ u
follow stop q = q
follow (move p r) q = move p (follow r q)

data Meet (s t : State) : Set where
  meet : ∀ {u} → s ↝ u → t ↝ u → Meet s t

forks : ∀ {s t u} → s ↝ t → s ↝ u → Meet t u
forks stop q = meet q stop
forks p stop = meet stop p
forks (move p r) (move q t) with trans (sym p) q
... | refl = forks r t

connect : ∀ {s t u} → Meet s t → Meet t u → Meet s u
connect (meet p q) (meet r t) with forks q r
... | meet a b = meet (follow p a) (follow t b)

fixed : ∀ {s t} → step s ≡ miss → s ↝ t → s ≡ t
fixed _ stop = refl
fixed p (move q _) with trans (sym p) q
... | ()

ends-equal : ∀ {s t} → step s ≡ miss → step t ≡ miss → Meet s t → s ≡ t
ends-equal p q (meet a b) = trans (fixed p a) (sym (fixed q b))

-- A run may be placed in any evaluation context. Using this form in
-- the logical relation also lets a recursive hypothesis escape in a
-- closure and be used later with a different continuation.
Runs : Job → Value → Set
Runs j v = ∀ k {u} → (return v ▷ k) ↝ u → (j ▷ k) ↝ u

complete : ∀ {j v} → Runs j v → (j ▷ []) ↝ (return v ▷ [])
complete r = r [] stop

unique : ∀ {s v w} → s ↝ (return v ▷ []) → s ↝ (return w ▷ []) → v ≡ w
unique p q with ends-equal refl refl (forks p q)
... | refl = refl

-- A blocked guard is a stop, even if a later substitution enables it.
Diverges : State → Set
Diverges s = ∀ t → step t ≡ miss → ¬ (s ↝ t)

-- Remove a prefix even if it enters a larger telescope.
remaining : ∀ {s t u} → s ↝ t → s ↝ u → step u ≡ miss → t ↝ u
remaining p q h with forks p q
... | meet l r with fixed h r
...   | refl = l

suffix : ∀ {s t v} → s ↝ t → s ↝ (return v ▷ []) → t ↝ (return v ▷ [])
suffix p q = remaining p q refl
