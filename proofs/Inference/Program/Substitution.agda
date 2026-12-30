{-# OPTIONS --safe --without-K #-}

-- Substitute values for the free slots of an open experiment, including
-- the continuations of suspended applications and pending alternatives.
open import Foundation
open import Inference.Program.Syntax

module Inference.Program.Substitution {Name : Set} (D : Language.Program Name)
  (σ : ℕ → Language.Value Name) where
open Language Name
open import Inference.Program.Match Name
open import Inference.Program.Machine D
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
task (apply f a) = apply (val f) (val a)
task (select r) = select (resume r)
task (guards r gs b ρ) = guards (resume r) gs b (env ρ)

act : State → State
act (j ▷ k) = task j ▷ map frame k

private
  slot : ∀ i ρ k {t} → step (run (var i) ρ ▷ k) ≡ hit t →
    step (run (var i) (env ρ) ▷ map frame k) ≡ hit (act t)
  slot _ [] k ()
  slot zero (_ ∷ _) k refl = refl
  slot (suc i) (_ ∷ ρ) k p = slot i ρ k p

  decide : ∀ r gs b ρ k a c {t} → Stable a c →
    branch r gs b ρ k a ≡ hit t →
    branch (resume r) gs b (env ρ) (map frame k) c ≡ hit (act t)
  decide r gs b ρ k blocked _ _ ()
  decide r gs b ρ k failed _ refl refl = refl
  decide r gs b ρ k (found xs) _ refl refl rewrite append xs ρ = refl

tick : ∀ s {t} → step s ≡ hit t → step (act s) ≡ hit (act t)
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
tick (run (invoke _ _) _ ▷ _) refl = refl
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
tick (apply (global _) _ ▷ _) refl = refl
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

steps : ∀ {s t} → s ↝ t → act s ↝ act t
steps stop = stop
steps (move {s} p r) = move (tick s p) (steps r)
