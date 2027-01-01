{-# OPTIONS --safe --without-K #-}

-- An executable proof producer for open terms. The allowance only
-- limits this search. Exhaustion never produces a certificate.
open import Inference.Program.Syntax

module Inference.Program.Execution {Name : Set} (D : Language.Program Name) where

open import Foundation
open Language Name
open import Inference.Program.Machine D
  using (State; Stack; _▷_; return; call-zero; apply; select; guard; retry; transparent; module Dynamics)
open import Inference.Program.Match Name using (probe; blocked)
open import Inference.Program.Readback Name
open import Inference.Program.Conversion D using (module Equations)
open import Evidence.Decision using (nat?)
open import Inference.Matching nat? using (codes)
import Data.Decision as C
import Inference.Unfolding as U
import Inference.Program.StateEquality D as StateEquality

-- At a terminal call the checked type can be an application of a
-- free family or an Id at a fixed carrier. Congruence builds the
-- whole comparison. Cancellation of the rigid application spine
-- also recovers the exact index obligations, even on a suspension.
data Form : Set where
  family : ℕ → Form
  binary : Form

identity-type : U.Body State → State → State → U.Body State
identity-type h l r = U.join (U.join h (U.call l)) (U.call r)

-- The suffix is in declaration order. Every domain and the final
-- result use the same leading index and the preceding operands.
private
  extend : ℕ → (ℕ → U.Body State) → U.Body State → U.Body State
  extend zero xs f = f
  extend (suc n) xs f = U.join (extend n xs f) (xs n)

module Search (lookup-body : Name → Choice Term) where
  open Dynamics lookup-body
  open Equations lookup-body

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

  -- A comparison may stop at data, at a test or at an open callee. Keep
  -- the complete retry and continuation. Exhaustion, missing arms and a
  -- function returned where data were expected produce neither proof.
  data Waiting : State → Set where
    withheld : ∀ {f k} → lookup-body f ≡ miss → Waiting (call-zero f ▷ k)
    hidden : ∀ {f v k} → lookup-body f ≡ miss → Waiting (apply (global f) v ▷ k)
    callee : ∀ {i v k} → Waiting (apply (neutral i) v ▷ k)
    row : ∀ {v ρ i p gs b bs k} → probe p v ≡ blocked →
      Waiting (select (retry v ρ i (arm p gs b bs)) ▷ k)
    guard′ : ∀ {v r p gs b ρ k} → probe p v ≡ blocked →
      Waiting (return v ▷ guard r p gs b ρ ∷ k)

  data StopReason : State → Set where
    data-end : ∀ {v} → Data v → StopReason (return v ▷ [])
    waiting : ∀ {t} → Waiting t → StopReason t

  record End (s : State) : Set where
    constructor endpoint
    field
      target : State
      prefix : s ↝ target
      halted : step target ≡ miss
      admissible : StopReason target
  open End public

  private
    pending : ∀ t → Choice (Waiting t)
    pending (call-zero f ▷ _) with lookup-body f in p
    ... | hit _ = miss
    ... | miss = hit (withheld p)
    pending (apply (global f) _ ▷ _) with lookup-body f in p
    ... | hit _ = miss
    ... | miss = hit (hidden p)
    pending (apply (neutral _) _ ▷ _) = hit callee
    pending (select (retry v ρ i (arm p gs b bs)) ▷ k) with probe p v in q
    ... | blocked = hit (row q)
    ... | _ = miss
    pending (return v ▷ guard r p gs b ρ ∷ k) with probe p v in q
    ... | blocked = hit (guard′ q)
    ... | _ = miss
    pending _ = miss

    recognize : ∀ t → Choice (StopReason t)
    recognize (return v ▷ []) with read v in p
    ... | hit c = hit (data-end (c , p))
    ... | miss = miss
    recognize t = then-match (pending t) (hit ∘ waiting)

  -- A tested expression may return a closure, or become suspended.
  -- Only a genuine suspension permits abstracting over its later result.
  data Subject (s : State) : Set where
    known : ∀ v → s ↝ (return v ▷ []) → Subject s
    deferred : ∀ {t} → s ↝ t → Waiting t → Subject s

  inspect-subject : ℕ → ∀ s → Choice (Subject s)
  inspect-subject n s with halt n s
  ... | miss = miss
  ... | hit (at-end (return v ▷ []) p _) = hit (known v p)
  ... | hit (at-end t p _) = then-match (pending t) (hit ∘ deferred p)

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
  -- A recursive call returns Id A x y. The argument of refl is
  -- the diagonal x = y. Only rigid applications support cancellation.
  module Identity (l r x y : State) where
    Indices = Def.Converts (U.call l) (U.call x) × Def.Converts (U.call r) (U.call y)
    Result = ∀ h → Def.Converts (identity-type h l r) (identity-type h x y)

    application : Indices → Result
    application (p , q) h = Def.rigid (Def.rigid Def.same p) q

    indices : Result → Indices
    indices h = let pq , q = Def.cancel (h (U.atom 0))
                in snd (Def.cancel pq) , q

  private
    append-arguments : ∀ n xs {x y} → Def.Converts x y → Def.Converts (extend n xs x) (extend n xs y)
    append-arguments zero xs p = p
    append-arguments (suc n) xs p = Def.rigid (append-arguments n xs p) Def.same

    cancel-arguments : ∀ n xs {x y} → Def.Converts (extend n xs x) (extend n xs y) → Def.Converts x y
    cancel-arguments zero xs p = p
    cancel-arguments (suc n) xs p = cancel-arguments n xs (fst (Def.cancel p))

  module Goal (l r z : State) where
    Left = Def.Converts (U.call l) (U.call z)
    Right = Def.Converts (U.call r) (U.call z)
    Claim = Left × Right

    Result : Form → Set
    Result (family n) = ∀ h xs → Def.Converts (extend n xs (U.join h (U.call l))) (extend n xs (U.join h (U.call z)))
    Result binary = Identity.Result l r z z

    application : ∀ shape → Claim → Result shape
    application (family n) (p , _) h xs = append-arguments n xs (Def.rigid Def.same p)
    application binary = Identity.application l r z z

    cancellable : Form → Set
    cancellable (family _) = l ≡ r
    cancellable binary = ⊤

    indices : ∀ shape → cancellable shape → Result shape → Claim
    indices (family n) eq h =
      let p = snd (Def.cancel (cancel-arguments n U.atom
             {x = U.join (U.atom 0) (U.call l)} {y = U.join (U.atom 0) (U.call z)} (h (U.atom 0) U.atom)))
      in p , subst (λ x → Def.Converts (U.call x) (U.call z)) eq p
    indices binary _ = Identity.indices l r z z

    decide : Run l → Run r → Run z → Dec Claim
    decide a b c = C.both (compare a c) (compare b c)

    -- Compare all three states in their own scopes. The same decision
    -- is used at a lexical site and on a symbolic input cell. In either
    -- case a common suspended continuation is enough for substitution.
    examine : C.Eq Name → ℕ → Choice (Dec Left × Dec Right)
    examine eq n = then-match (stop-at n z) λ c →
      then-match (stop-at n l) λ a → then-match (stop-at n r) λ b →
      hit (Stopped.decide a c eq , Stopped.decide b c eq)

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
    later c e σ = S.val σ (value c) , finish e σ (S.Changing.steps σ lookup-body (path c))

    -- Failure of a suspended test can be observed against data or
    -- against another suspended test with a different continuation.
    obstructed : C.Eq Name → ℕ → Choice (¬ Claim)
    obstructed eq n with stop-at n l | stop-at n z
    ... | hit (endpoint _ _ _ (data-end _)) | _ = miss
    ... | hit a | hit b with Stopped.decide a b eq
    ...   | yes _ = miss
    ...   | no h = hit (h ∘ fst)
    obstructed eq n | _ | _ = miss

open Search transparent public
