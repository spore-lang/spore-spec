{-# OPTIONS --safe --without-K #-}

-- Substitute values for the free slots of an open experiment, including
-- the continuations of suspended applications and pending alternatives.
open import Foundation
open import Evidence.Decision using (miss≠hit)
open import Inference.Program.Syntax

module Inference.Program.Substitution {Name : Set} (D : Language.Program Name)
  (σ : ℕ → Language.Value Name) where
open Language Name
open import Inference.Program.Match Name
open import Inference.Program.Machine D
  using (Retry; retry; Frame; fun; arg; first; second; side; let-body; cases; guard;
         Job; run; return; call-zero; apply; select; guards; State; Stack; _▷_; branch; transparent; module Dynamics)
open Change σ public using (val; env)
open Change σ using (Stable; stable; append)

resume : Retry → Retry
resume (retry x ρ i bs) = retry (val x) (env ρ) i bs

frame : Frame → Frame
frame (fun a ρ) = fun a (env ρ)
frame (arg v) = arg (val v)
frame (first c t ρ) = first c t (env ρ)
frame (second c v) = second c (val v)
frame (side s) = side s
frame (let-body t ρ) = let-body t (env ρ)
frame (cases bs ρ) = cases bs (env ρ)
frame (guard r p gs b ρ) = guard (resume r) p gs b (env ρ)

task : Job → Job
task (run t ρ) = run t (env ρ)
task (return v) = return (val v)
task (call-zero f) = call-zero f
task (apply f a) = apply (val f) (val a)
task (select r) = select (resume r)
task (guards r gs b ρ) = guards (resume r) gs b (env ρ)

-- The existing frames contain source values. A caller attached after
-- substitution lives in the target environment and stays untouched.
plug : Stack → State → State
plug tail (j ▷ k) = task j ▷ (map frame k ++ tail)

act : State → State
act = plug []

module Changing (lookup-body : Name → Choice Term) where
  open Dynamics lookup-body

  private
    slot : ∀ {tail} i ρ k {t} → step (run (var i) ρ ▷ k) ≡ hit t →
      step (run (var i) (env ρ) ▷ (map frame k ++ tail)) ≡ hit (plug tail t)
    slot _ [] k ()
    slot zero (_ ∷ _) k refl = refl
    slot (suc i) (_ ∷ ρ) k p = slot i ρ k p

    decide : ∀ {tail} r gs b ρ k a c {t} → Stable a c →
      branch r gs b ρ k a ≡ hit t →
      branch (resume r) gs b (env ρ) (map frame k ++ tail) c ≡ hit (plug tail t)
    decide r gs b ρ k blocked _ _ ()
    decide r gs b ρ k failed _ refl refl = refl
    decide r gs b ρ k (found xs) _ refl refl rewrite append xs ρ = refl

  tick : ∀ {tail} s {t} → step s ≡ hit t → step (plug tail s) ≡ hit (plug tail t)
  tick (run (var i) ρ ▷ k) p = slot i ρ k p
  tick (run (integer _) _ ▷ _) refl = refl
  tick (run (bit _) _ ▷ _) refl = refl
  tick (run sole _ ▷ _) refl = refl
  tick (run (nil _) _ ▷ _) refl = refl
  tick (run (put _ _ _) _ ▷ _) refl = refl
  tick (run (inject _ _ _) _ ▷ _) refl = refl
  tick (run (grow _ _ _ _) _ ▷ _) refl = refl
  tick (run (lam _ _) _ ▷ _) refl = refl
  tick (run (app _ _) _ ▷ _) refl = refl
  tick (run (let-in _ _) _ ▷ _) refl = refl
  tick (run (entry _) _ ▷ _) refl = refl
  tick (run (invoke _ []) _ ▷ _) refl = refl
  tick (run (invoke _ (_ ∷ _)) _ ▷ _) refl = refl
  tick (run (match _ _) _ ▷ _) refl = refl
  tick (return _ ▷ []) ()
  tick (return _ ▷ fun _ _ ∷ _) refl = refl
  tick (return _ ▷ arg _ ∷ _) refl = refl
  tick (return _ ▷ first _ _ _ ∷ _) refl = refl
  tick (return _ ▷ second _ _ ∷ _) refl = refl
  tick (return _ ▷ side _ ∷ _) refl = refl
  tick (return _ ▷ let-body _ _ ∷ _) refl = refl
  tick (return _ ▷ cases _ _ ∷ _) refl = refl
  tick (return v ▷ guard r p gs b ρ ∷ k) =
    decide r gs b ρ k (probe p v) (probe p (val v)) (stable p v)
  tick (apply (closure _ _) _ ▷ _) refl = refl
  tick (call-zero f ▷ _) p with lookup-body f
  ... | miss = abort (miss≠hit p)
  ... | hit t with p
  ...   | refl = refl
  tick (apply (global f) _ ▷ _) p with lookup-body f
  ... | miss = abort (miss≠hit p)
  ... | hit t with p
  ...   | refl = refl
  tick (apply (neutral _) _ ▷ _) ()
  tick (apply (other _ _) _ ▷ _) ()
  tick (apply (lit _) _ ▷ _) ()
  tick (apply (flag _) _ ▷ _) ()
  tick (apply one _ ▷ _) ()
  tick (apply none _ ▷ _) ()
  tick (apply (pack _ _ _) _ ▷ _) ()
  tick (apply (wrap _ _) _ ▷ _) ()
  tick (select (retry _ _ _ end) ▷ _) ()
  tick (select (retry v ρ i (arm p gs b bs)) ▷ k) =
    decide (retry v ρ (suc i) bs) gs b ρ k (probe p v) (probe p (val v)) (stable p v)
  tick (guards _ done _ _ ▷ _) refl = refl
  tick (guards _ (check _ _ _) _ _ ▷ _) refl = refl

  under : ∀ tail {s t} → s ↝ t → plug tail s ↝ plug tail t
  under _ stop = stop
  under k (move {s} p r) = move (tick {k} s p) (under k r)

  steps : ∀ {s t} → s ↝ t → act s ↝ act t
  steps = under []

  -- The new continuation need not be an image of any source stack.
  replay : ∀ {j v} → (j ▷ []) ↝ (return v ▷ []) → Runs (task j) (val v)
  replay p k q = follow (under k p) q

  -- A substitution may enable another match. Split a completed run at the
  -- last state of the original machine, before any newly enabled step or
  -- use of the extra caller. This construction only follows the given run.
  record Split (tail : Stack) (s t : State) : Set where
    constructor split-at
    field
      original : State
      before : s ↝ original
      stopped : step original ≡ miss
      after : plug tail original ↝ t

    rebuild : plug tail s ↝ t
    rebuild = follow (under tail before) after

    unique-stop : ∀ {u} → s ↝ u → step u ≡ miss → original ≡ u
    unique-stop p q = ends-equal stopped q (forks before p)

  split : ∀ tail {s t} → plug tail s ↝ t → step t ≡ miss → Split tail s t
  split tail {s} p q with step s in e
  ... | miss = split-at s stop e p
  ... | hit u with p
  ...   | stop = abort (miss≠hit (trans (sym q) (tick {tail} s e)))
  ...   | move r ps with trans (sym (tick {tail} s e)) r
  ...     | refl with split tail {u} ps q
  ...       | split-at t h b a = split-at t (move e h) b a

  diverges : ∀ tail {s} → Diverges s → Diverges (plug tail s)
  diverges tail {s} d t h p with split tail {s} p h
  ... | split-at u r e _ = d u e r

open Changing transparent public
