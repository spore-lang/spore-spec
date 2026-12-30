{-# OPTIONS --safe --without-K #-}

-- An executable proof producer for open terms. The allowance only
-- limits this search. Exhaustion or blocking produces no certificate.
open import Inference.Program.Syntax

module Inference.Program.Execution {Name : Set} (D : Language.Program Name) where

open import Foundation
open Language Name
open import Inference.Program.Machine D
open import Inference.Program.Match Name using (probe; blocked)
open import Inference.Program.Readback Name
open import Inference.Program.Conversion D
open import Evidence.Decision using (nat?)
open import Inference.Matching nat? using (codes)
import Inference.Unfolding as U

private
  variable
    s t : State

record Run (s : State) : Set where
  constructor ran
  field
    value : Value
    path : s ↝ (return value ▷ [])
    output : Data value

  normal = forward (result′ path (snd output))
open Run public

private
  -- A depleted allowance is never evidence of a stuck computation.
  data Halt (s : State) : Set where
    at-end : ∀ t → s ↝ t → step t ≡ miss → Halt s

  halt : ℕ → ∀ s → Choice (Halt s)
  halt n s with step s in p
  ... | miss = hit (at-end s stop p)
  halt zero s | hit t = miss
  halt (suc n) s | hit t = then-match (halt n t) λ { (at-end u q r) →
    hit (at-end u (move p q) r) }

  finish : Halt s → Choice (Run s)
  finish (at-end (return v ▷ []) h _) with read v in p
  ... | hit c = hit (ran v h (c , p))
  ... | miss = miss
  finish _ = miss

execute : ℕ → ∀ s → Choice (Run s)
execute n s = then-match (halt n s) finish

-- Only a genuine blocked probe qualifies, not a missing arm, a bad
-- application or a function returned where data were expected.
data Waiting : State → Set where
  row : ∀ {v ρ i p gs b bs k} → probe p v ≡ blocked →
    Waiting (select (retry v ρ i (arm p gs b bs)) ▷ k)
  guard′ : ∀ {v r p gs b ρ k} → probe p v ≡ blocked →
    Waiting (return v ▷ guard r p gs b ρ ∷ k)

private
  waiting : ∀ t → Choice (Waiting t)
  waiting (select (retry v ρ i (arm p gs b bs)) ▷ k) with probe p v in q
  ... | blocked = hit (row q)
  ... | _ = miss
  waiting (return v ▷ guard r p gs b ρ ∷ k) with probe p v in q
  ... | blocked = hit (guard′ q)
  ... | _ = miss
  waiting _ = miss

  cannot : Waiting t → step t ≡ miss → ∀ {v} → t ↝ (return v ▷ []) → ⊥
  cannot () _ stop
  cannot _ e (move p _) with trans (sym e) p
  ... | ()

data Suspended (s : State) : Set where
  paused : s ↝ t → Waiting t → step t ≡ miss → Suspended s

suspend : ℕ → ∀ s → Choice (Suspended s)
suspend n s = then-match (halt n s) λ { (at-end t h p) →
  then-match (waiting t) λ r → hit (paused h r p) }

apart : Suspended s → Run t → ¬ Def.Converts (U.call s) (U.call t)
apart (paused h r p) a c with backward (snd (Def.transports c) (normal a))
... | result′ q _ = cannot r p (suffix h q)

-- Once data are already present, decide the very same conversion by
-- comparing the codes. This avoids repeating all the machine steps.
compare : Run s → Run t → Dec (Def.Converts (U.call s) (U.call t))
compare l r with codes (fst (output l)) (fst (output r))
... | yes p = yes (Def.common (normal l) (normal r) p)
... | no ne = no (ne ∘ Def.reflects (normal l) (normal r))
