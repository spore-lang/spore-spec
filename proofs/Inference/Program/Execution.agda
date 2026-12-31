{-# OPTIONS --safe --without-K #-}

-- An executable proof producer for open terms. The allowance only
-- limits this search. Exhaustion never produces a certificate.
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
import Data.Decision as C
import Inference.Unfolding as U
import Inference.Program.StateEquality D as StateEquality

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
-- three final results require data readback or a suspended test.
evaluate : ℕ → ∀ s → Choice (Σ Value λ v → s ↝ (return v ▷ []))
evaluate n s = then-match (halt n s) returned

-- A comparison may stop at data or at a genuinely blocked test. Keep
-- the complete retry and continuation. Exhaustion, missing arms and a
-- function returned where data were expected produce neither proof.
data StopReason : State → Set where
  data-end : ∀ {v} → Data v → StopReason (return v ▷ [])
  row : ∀ {v ρ i p gs b bs k} → probe p v ≡ blocked →
    StopReason (select (retry v ρ i (arm p gs b bs)) ▷ k)
  guard′ : ∀ {v r p gs b ρ k} → probe p v ≡ blocked →
    StopReason (return v ▷ guard r p gs b ρ ∷ k)

record End (s : State) : Set where
  constructor endpoint
  field
    target : State
    prefix : s ↝ target
    halted : step target ≡ miss
    admissible : StopReason target
open End public

private
  recognize : ∀ t → Choice (StopReason t)
  recognize (return v ▷ []) with read v in p
  ... | hit c = hit (data-end (c , p))
  ... | miss = miss
  recognize (select (retry v ρ i (arm p gs b bs)) ▷ k) with probe p v in q
  ... | blocked = hit (row q)
  ... | _ = miss
  recognize (return v ▷ guard r p gs b ρ ∷ k) with probe p v in q
  ... | blocked = hit (guard′ q)
  ... | _ = miss
  recognize _ = miss

stop-at : ℕ → ∀ s → Choice (End s)
stop-at n s = then-match (halt n s) λ { (at-end t h p) →
  then-match (recognize t) λ r → hit (endpoint t h p r) }

execute : ℕ → ∀ s → Choice (Run s)
execute n s with stop-at n s
... | hit (endpoint _ h _ (data-end c)) = hit (ran _ h c)
... | _ = miss

-- Equality is checked on the full states, not just their scrutinees.
-- Conversely, any derivation of conversion forces this equality.
module Stopped (a : End s) (b : End t) where
  Same = target a ≡ target b
  Equal = Def.Converts (U.call s) (U.call t)

  sound : Same → Equal
  sound e = via (meet (subst (s ↝_) e (prefix a)) (prefix b))

  exact : Equal → Same
  exact e = ends-equal (halted a) (halted b)
    (forks (prefix a) (reaches e (prefix b) (halted b)))

  decide : C.Eq Name → Dec Equal
  decide eq with StateEquality.state? eq (target a) (target b)
  ... | yes p = yes (sound p)
  ... | no ne = no (ne ∘ exact)

-- Once data are already present, decide the very same conversion by
-- comparing the codes. This avoids repeating all the machine steps.
compare : Run s → Run t → Dec (Def.Converts (U.call s) (U.call t))
compare l r with codes (fst (output l)) (fst (output r))
... | yes p = yes (Def.common (normal l) (normal r) p)
... | no ne = no (ne ∘ Def.reflects (normal l) (normal r))

-- A refl leaf may have additional lexical binders. Keep its machine
-- state independent of the two endpoints. Family replay is the special
-- case in which all three states start in the same environment.
import Inference.Program.Substitution D as S
module Goal (l r z : State) where
  Left = Def.Converts (U.call l) (U.call z)
  Right = Def.Converts (U.call r) (U.call z)
  Claim = Left × Right

  decide : Run l → Run r → Run z → Dec Claim
  decide a b c = C.both (compare a c) (compare b c)

  After : (ℕ → Value) → Value → Set
  After σ v = let ends = λ s → S.act σ s ↝ (return v ▷ [])
              in ends l × ends r × ends z

  Instantiated : (ℕ → Value) → Stack → Set
  Instantiated σ k = let eq = λ s → Def.Converts (U.call (S.plug σ k s)) (U.call (S.plug σ k z))
                     in eq l × eq r

  commutes : Claim → ∀ σ k → Instantiated σ k
  commutes (p , q) σ k = within σ k p , within σ k q

  settle : Claim → ∀ σ k {t} → S.plug σ k z ↝ t → step t ≡ miss →
    (S.plug σ k l ↝ t) × (S.plug σ k r ↝ t)
  settle e σ k p h = reaches (fst (commutes e σ k)) p h , reaches (snd (commutes e σ k)) p h

  finish : Claim → ∀ σ {v} → S.act σ z ↝ (return v ▷ []) → After σ v
  finish e σ h with settle e σ [] h refl
  ... | p , q = p , q , h

  later : Run z → Claim → ∀ σ → Σ Value (After σ)
  later c e σ = S.val σ (value c) , finish e σ (S.steps σ (path c))

  -- Failure of a suspended test can be observed against data or
  -- against another suspended test with a different continuation.
  obstructed : C.Eq Name → ℕ → Choice (¬ Claim)
  obstructed eq n with stop-at n l | stop-at n z
  ... | hit (endpoint _ _ _ (data-end _)) | _ = miss
  ... | hit a | hit b with Stopped.decide a b eq
  ...   | yes _ = miss
  ...   | no h = hit (h ∘ fst)
  obstructed eq n | _ | _ = miss
