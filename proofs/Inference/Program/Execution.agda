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

  returned : Halt s → Choice (Σ Value λ v → s ↝ (return v ▷ []))
  returned (at-end (return v ▷ []) h _) = hit (v , h)
  returned _ = miss

-- A scrutinee or a local definition can carry a function. Only the
-- conversion of the three final results requires data readback.
evaluate : ℕ → ∀ s → Choice (Σ Value λ v → s ↝ (return v ▷ []))
evaluate n s = then-match (halt n s) returned

execute : ℕ → ∀ s → Choice (Run s)
execute n s with evaluate n s
... | miss = miss
... | hit (v , h) with read v in p
...   | hit c = hit (ran v h (c , p))
...   | miss = miss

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

-- Decide against a *returned* argument. A blocked probe can refute
-- conversion to data even when the endpoint has no readback. Neither
-- exhaustion nor a partial projection is a comparison result.
data Against (s t : State) : Set where
  same-data : Run s → Def.Converts (U.call s) (U.call t) → Against s t
  apart-data : ¬ Def.Converts (U.call s) (U.call t) → Against s t

comparison-result : Against s t → Bool
comparison-result (same-data _ _) = true
comparison-result (apart-data _) = false

against : ℕ → ∀ s → Run t → Choice (Against s t)
against n s z with execute n s
... | miss = then-match (suspend n s) λ p → hit (apart-data (apart p z))
... | hit a with compare a z
...   | yes e = hit (same-data a e)
...   | no h = hit (apart-data h)

-- A refl leaf may have additional lexical binders. Keep its machine
-- state independent of the two endpoints. Family replay is the special
-- case in which all three states start in the same environment.
import Inference.Program.Substitution D as S
import Data.Decision as C

module Goal (l r z : State) where
  Claim : Set
  Claim = Def.Converts (U.call l) (U.call z) × Def.Converts (U.call r) (U.call z)

  decide : Run l → Run r → Run z → Dec Claim
  decide a b c = C.both (compare a c) (compare b c)

  After : (ℕ → Value) → Value → Set
  After σ v = let ends = λ s → S.act σ s ↝ (return v ▷ [])
              in ends l × ends r × ends z

  later : Run l → Run r → Run z → Claim → ∀ σ → Σ Value (After σ)
  later a b c (p , q) σ = S.val σ (value c) , change a p , change b q , S.steps σ (path c)
    where
    change : ∀ {s} (h : Run s) → Def.Converts (U.call s) (U.call z) →
      S.act σ s ↝ (return (S.val σ (value c)) ▷ [])
    change h e =
      let same = Endpoints.reflects (path h) (path c) (snd (output h)) (snd (output c)) e
      in S.steps σ (subst (λ v → _ ↝ (return v ▷ [])) same (path h))

  private
    _>>=_ = then-match

  obstructed : ℕ → Choice (¬ Claim)
  obstructed n = do
    s ← suspend n l
    w ← execute n z
    hit λ e → apart s w (fst e)
