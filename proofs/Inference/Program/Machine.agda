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
  call-zero : Name → Job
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

-- Only an invocation requests a definition. A nullary call drops
-- the lexical environment before lookup, including a denied lookup.
-- Tracing and execution inspect the same instruction. A denied
-- lookup leaves the application, argument and caller entirely intact.
data CallHead (f : Name) : State → Env → Stack → Set where
  zero-lookup : ∀ {k} → CallHead f (call-zero f ▷ k) [] k
  global-lookup : ∀ {x k} → CallHead f (apply (global f) x ▷ k) (x ∷ []) k

data Instruction (s : State) : Set where
  control : Choice State → Instruction s
  consult : ∀ {f ρ k} → CallHead f s ρ k → Instruction s

instruction : ∀ s → Instruction s
instruction (run (var i) ρ ▷ k) = control (then-match (at i ρ) λ x → hit (return x ▷ k))
instruction (run (integer i) ρ ▷ k) = control (hit (return (lit i) ▷ k))
instruction (run (bit b) ρ ▷ k) = control (hit (return (flag b) ▷ k))
instruction (run sole ρ ▷ k) = control (hit (return one ▷ k))
instruction (run (nil _) ρ ▷ k) = control (hit (return none ▷ k))
instruction (run (put c l r) ρ ▷ k) = control (hit (run l ρ ▷ first c r ρ ∷ k))
instruction (run (inject s _ t) ρ ▷ k) = control (hit (run t ρ ▷ side s ∷ k))
instruction (run (grow _ _ s t) ρ ▷ k) = control (hit (run t ρ ▷ side s ∷ k))
instruction (run (lam _ b) ρ ▷ k) = control (hit (return (closure b ρ) ▷ k))
instruction (run (app f a) ρ ▷ k) = control (hit (run f ρ ▷ fun a ρ ∷ k))
instruction (run (let-in t b) ρ ▷ k) = control (hit (run t ρ ▷ let-body b ρ ∷ k))
instruction (run (entry f) ρ ▷ k) = control (hit (return (global f) ▷ k))
instruction (run (invoke f []) ρ ▷ k) = control (hit (call-zero f ▷ k))
instruction (run (invoke f (x ∷ xs)) ρ ▷ k) = control (hit (run (apply-all (app (entry f) x) xs) ρ ▷ k))
instruction (run (match e bs) ρ ▷ k) = control (hit (run e ρ ▷ cases bs ρ ∷ k))
instruction (return v ▷ []) = control miss
instruction (return v ▷ fun a ρ ∷ k) = control (hit (run a ρ ▷ arg v ∷ k))
instruction (return v ▷ arg f ∷ k) = control (hit (apply f v ▷ k))
instruction (return v ▷ first c t ρ ∷ k) = control (hit (run t ρ ▷ second c v ∷ k))
instruction (return v ▷ second c x ∷ k) = control (hit (return (pack c x v) ▷ k))
instruction (return v ▷ side c ∷ k) = control (hit (return (wrap c v) ▷ k))
instruction (return v ▷ let-body t ρ ∷ k) = control (hit (run t (v ∷ ρ) ▷ k))
instruction (return v ▷ cases bs ρ ∷ k) = control (hit (select (retry v ρ 0 bs) ▷ k))
instruction (return v ▷ guard r p gs b ρ ∷ k) = control (branch r gs b ρ k (probe p v))
instruction (apply (closure b ρ) a ▷ k) = control (hit (run b (a ∷ ρ) ▷ k))
instruction (call-zero f ▷ k) = consult zero-lookup
instruction (apply (global f) a ▷ k) = consult global-lookup
instruction (apply _ _ ▷ _) = control miss
instruction (select (retry _ _ _ end) ▷ _) = control miss
instruction (select (retry v ρ i (arm p gs b bs)) ▷ k) = control (branch (retry v ρ (suc i) bs) gs b ρ k (probe p v))
instruction (guards r done t ρ ▷ k) = control (hit (run t ρ ▷ k))
instruction (guards r (check p e gs) t ρ ▷ k) = control (hit (run e ρ ▷ guard r p gs t ρ ∷ k))

transparent : Name → Choice Term
transparent f = hit (body (D f))

module Dynamics (lookup-body : Name → Choice Term) where
  advance : ∀ {s} → Instruction s → Choice State
  advance (control s) = s
  advance (consult {f} {ρ} {k} _) = then-match (lookup-body f) λ t → hit (run t ρ ▷ k)

  step : State → Choice State
  step s = advance (instruction s)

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

open Dynamics transparent public
