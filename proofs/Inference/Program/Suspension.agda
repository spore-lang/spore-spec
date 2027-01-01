{-# OPTIONS --safe --without-K #-}

-- A transparent consumer may compute without inspecting an argument
-- whose head is blocked. Factor the argument out of all three states
-- at once. Its fresh slot is justified by an actual terminating run,
-- even when the demand arose deep inside a recursive definition.
open import Foundation
open import Data.Dickson using (Fin)
open import Data.Decision using (position?)
open import Inference.Program.Syntax

module Inference.Program.Suspension {m : ℕ} (D : Language.Program (Fin m)) where

open Language (Fin m)
open import Inference.Program.Machine D
open import Inference.Program.Continuation D
open import Inference.Program.Transparency D using (Access; module Access)
open import Inference.Program.StateEquality D using (state?)
import Inference.Program.Substitution D as S
import Inference.Program.Congruence D as C

Assignment = ℕ → Value

record Question : Set where
  constructor ask
  field lhs rhs operand : State
open Question

map-states : (State → State) → Question → Question
map-states f (ask l r z) = ask (f l) (f r) (f z)

Ready : Question → Assignment → Set
Ready (ask l r z) σ = Finishes (S.act σ l) × Finishes (S.act σ r) × Finishes (S.act σ z)

private
  variable
    s t u : State
    g : Question
    σ τ : Assignment
    x : Value

Progress : (State → State) → Assignment → Assignment → Set
Progress f σ τ = ∀ s k → S.plug σ k s ↝ S.plug τ k (f s)

record Stage (g : Question) : Set where
  constructor stage
  field
    next : State → State
    step′ : ∀ σ → Ready g σ → Σ Assignment (Progress next σ)

  changed = map-states next g
open Stage

private
  preserve : ∀ {f} → Progress f σ τ → Ready g σ → Ready (map-states f g) τ
  preserve {g = ask l r z} h ((a , p) , (b , q) , (c , w)) =
    (a , suffix (h l []) p) , (b , suffix (h r []) q) , (c , suffix (h z []) w)

  compose : (a : Stage g) → Stage (changed a) → Stage g
  compose {g} a b = stage (next b ∘ next a) λ σ ok →
    let τ , h = step′ a σ ok
        υ , k = step′ b τ (preserve {g = g} {f = next a} h ok)
    in υ , λ s l → follow (h s l) (k (next a s) l)

-- Keep the original hypothesis-free substitution theorem when no
-- consumer requires a cut. Only the second rule uses termination.
data Plan (g : Question) : Set where
  plain : Plan g
  cut : Stage g → Plan g

image : Plan g → State → State
image plain = id
image (cut a) = next a

Needs : Plan g → Assignment → Set
Needs plain _ = ⊤
Needs {g} (cut _) σ = Ready g σ

supply : (p : Plan g) → Ready g σ → Needs p σ
supply plain _ = tt
supply (cut _) e = e

progress : (p : Plan g) → ∀ σ → Needs p σ → Σ Assignment (Progress (image p) σ)
progress plain σ _ = σ , λ _ _ → stop
progress (cut a) σ ok = step′ a σ ok

private
  record Rewrite (u s : State) : Set where
    constructor rewrite-to
    field
      target : State
      replay : ∀ σ v → S.act σ u ↝ (return v ▷ []) → ∀ k →
        S.plug σ k s ↝ S.plug (extend v σ) k target

  keep : Rewrite u s
  keep {s = s} = rewrite-to (shift s) λ σ v _ k →
    subst (S.plug σ k s ↝_) (sym (Fresh.weaken v σ s k)) stop

  use : (a : Pending s) → C.Under u (Pending.core a) → Rewrite u s
  use a h = rewrite-to (Pending.consumer a) λ σ v q → Pending.supply a σ (h σ q)

module Build (boundary : Access) (n : ℕ) where
  open Access boundary using (module ToFull; module Read)
  open Rewrite
  module Align = C.Search boundary n

  private
    inspect : ∀ s → Choice (Pending s)
    inspect s with Read.stop-at n s
    ... | hit (Read.endpoint _ p _ (Read.waiting _)) = hit (split (ToFull.steps p))
    ... | _ = miss

    reduce : ∀ u s → Rewrite u s
    reduce u s with inspect s
    ... | miss = keep
    ... | hit a@(pending x l h) with state? position? x u
    ...   | yes refl = use a (λ _ q → q)
    ...   | no _ with Align.align-pending u x
    ...     | hit eq = use a eq
    ...     | miss = keep

    -- A consumer always needs a slot. With no consumer introduce
    -- one only for a genuine comparison between distinct stops.
    share : State → State → Bool
    share u s with inspect s
    ... | miss = false
    ... | hit (pending x _ _) with state? position? x u
    ...   | yes _ = false
    ...   | no _ with Align.align-pending u x
    ...     | hit _ = true
    ...     | miss = false

    needed : Question → Bool → State → Stack → Bool
    needed _ _ _ (_ ∷ _) = true
    needed _ false _ [] = false
    needed g true u [] with share u (lhs g)
    ... | true = true
    ... | false = share u (rhs g)

    choose : ∀ (g : Question) (is-operand : Bool) s →
      (∀ {σ} → Ready g σ → Finishes (S.act σ s)) → Choice (Stage g)
    choose g z s available with inspect s
    ... | miss = miss
    ... | hit (pending u l p) with needed g z u l
    ...   | false = miss
    ...   | true =
      hit (stage (λ t → target (reduce u t)) λ σ ok →
        let v , path = recover σ u l p (available ok)
        in extend v σ , λ t → replay (reduce u t) σ v path)

    first-cut : ∀ g → Choice (Stage g)
    first-cut g with choose g false (lhs g) fst
    ... | hit a = hit a
    ... | miss with choose g false (rhs g) (fst ∘ snd)
    ...   | hit a = hit a
    ...   | miss = choose g true (operand g) (snd ∘ snd)

    repeat : ℕ → ∀ g → Plan g
    repeat zero _ = plain
    repeat (suc d) g with first-cut g
    ... | miss = plain
    ... | hit a with repeat d (changed a)
    ...   | plain = cut a
    ...   | cut b = cut (compose a b)

  normalize : ∀ g → Plan g
  normalize = repeat n
