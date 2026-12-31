{-# OPTIONS --safe --without-K #-}

-- Bridge used by the type-checker's test-only source/image reader.
-- Inputs contain raw syntax and projected graph cells, never typing
-- proofs, proof terms for decrease, or a hand-supplied evaluation.
open import Foundation using (ℕ)

module Inference.Program.Replay (m : ℕ) where

open Foundation public
open import Data.Dickson public using (Fin; first; more)
open import Inference.Program.Syntax public
open import Inference.Program.Flow public using (Table; Matrix; cell; end-row)

open Language (Fin m) public
open import Evidence.Decision using (Witness; extract)
open import Data.Decision using (accepts; position?)
open import Data.WellFounded using (WF; Acc; no-chain)
open import Inference.Program.Flow using (module Edges; position; graph)
open import Inference.Comparison using (maximum)
import Data.Matrix as M
import Data.Saturation as Sat
import Inference.Program.Rank as Rank
import Inference.Program.Forwarding as F
open import Inference.Program.Patterns using (free; Context)
import Inference.Program.Machine as Machine
import Inference.Program.Execution as E
import Inference.Program.Simulation as S
import Inference.Program.Demand as W
import Inference.Program.Typing as T
import Inference.Program.Check as C
import Inference.Program.Capture as Capture
import Inference.Program.Decision as A
import Inference.Program.Conversion as V
import Inference.Unfolding as U

-- Recompute the common matrix width from the formal telescopes.
-- Supplying a smaller table to hide a column is a type error here.
private
  widest : ∀ {k} → (Fin k → Definition) → ℕ
  widest {zero} _ = 0
  widest {suc k} group = maximum (length (domains (group first))) (widest (group ∘ more))

table-for : (D : Program) → (Fin m → Fin m → List (Matrix (widest D))) → Table m
table-for D = graph (widest D)

-- Keep the parameter positions of stored calls separate from the
-- direct matrix: a strict closure descent never changes an input cell.
module Inspect (D : Program) (direct : Table m) (ok : Witness (C.definitions D direct)) =
  Capture.Analysis D direct (extract (C.definitions D direct) ok)

-- A caller's free slots are in binder order. The pattern telescope
-- and lexical locals are pushed in front of these slots.
locals : ℕ → List Ty → Env
locals i [] = []
locals i (a ∷ as) = neutral i ∷ locals (suc i) as

record Query : Set where
  constructor query
  field
    types : List Ty
    carrier : Ty
    left-end right-end witness : Term

  Γ : Context
  Γ = map (λ a → a , free) types

  ρ : Env
  ρ = locals 0 types

-- A rejected summary has to arise from the direct edges and violate
-- the same criterion used for acceptance. An overapproximation can
-- preclude such a certificate even when the program terminates.
module Loop (D : Program) (direct : Table m) (f : Fin m) where
  open Edges direct
  open Rank D
  open Calls direct
  open C D direct
  open T D direct

  bodies : Witness definitions → Definitions
  bodies = extract definitions

  private
    raw = Table.direct direct
    module Bad = Sat.Refutation raw f

    no-closure : Matrix (Table.width direct) → Choice (¬ (Σ _ (Sat.Certifies raw)))
    no-closure A with Bad.bad? A
    ... | yes h = hit (Bad.impossible A h)
    ... | no _ = miss

  refute : ∀ A → Witness (no-closure A) → ¬ (Σ _ (Sat.Certifies raw))
  refute A = extract (no-closure A)

  private
    flat = stationary f

    obey : ∀ g x y → ¬ (g ≡ strong) → (g ≡ weak → x ≡ y) → Size.Holds g x y
    obey unknown _ _ _ _ = tt
    obey weak _ _ _ same = same refl
    obey strong _ _ impossible _ = abort (impossible refl)

  -- Any weak permutation is repeatable at equal components.
  -- The constant assignment below suffices to refute WF. To refute
  -- accessibility at an actual call, check the equalities there.
  Coincides : Witness flat → Axes → Set
  Coincides e n = ∀ i j → M.entry (fst (extract flat e)) i j ≡ weak →
    n (position i) ≡ n (position j)

  private
    repeats : (e : Witness flat) → ∀ n → (∀ j → Acc Below (n j)) →
      Coincides e n → ¬ Acc Call (f , n)
    repeats e n ready same h = no-chain (λ _ → f , n) h
      (λ _ → A , p , (λ i → ready (position i)) , λ i j → obey (M.entry A i j) _ _ (q i j) (same i j))
      where
      A = fst (extract flat e)
      p = fst (snd (extract flat e))
      q = snd (snd (extract flat e))

  stalled : (e : Witness flat) → ∀ xs ys → Values (domains (D f)) xs ys →
    Coincides e (sizes (domains (D f)) xs ys) → ¬ Acc Call (f , sizes (domains (D f)) xs ys)
  stalled e xs ys h = repeats e (sizes (domains (D f)) xs ys) (prepared h)

  fails : Witness flat → ¬ WF Call
  fails e wf = repeats e base (λ _ → accessible unit trivial) (λ _ _ _ → refl) (wf _)

module Review (D : Program) (direct : Table m) (question : Query) where
  open Query question hiding (ρ)
  open Rank.Calls D direct
  open T D direct
  open C D direct
  open Machine D using (run; _▷_)
  open E D
  open V D using (module Def; module Endpoints)

  -- One checked query feeds flat replay, branch search and the kernel
  -- interpretation. None of these may substitute a different witness.
  record Typed : Set where
    constructor checked-query
    field
      definitions-ok : Definitions
      decreasing : WF Call
      lhs-ok : Has miss Γ left-end carrier
      rhs-ok : Has miss Γ right-end carrier
      witness-ok : Has miss Γ witness carrier
    module Total = A.Checked D direct definitions-ok decreasing

  private
    _>>=_ = then-match

  typecheck : Choice Typed
  typecheck = do
    defs ← definitions
    wf ← terminate
    l ← check-at miss Γ left-end carrier
    r ← check-at miss Γ right-end carrier
    z ← check-at miss Γ witness carrier
    hit (checked-query defs wf l r z)

  module AtInputs (ρ : Env) where
    start : Term → Machine.State D
    start t = run t ρ ▷ []

    observation : ∀ {t} → Run (start t) → List ℕ × Value
    observation r =
      W.rows D (S.demand D (path r) (output r) (snd (S.inputs D ρ))) , value r

    record Evidence : Set where
      constructor checked
      field
        typed : Typed
        lhs : Run (start left-end)
        rhs : Run (start right-end)
        refl-argument : Run (start witness)

      module Total = Typed.Total typed

      -- The same observed definitions can also certify a whole family
      -- of calls, independently of the chosen example or its run.
      module Redirect (target : Fin m → Fin m) where
        π = F.redirect target true
        Required = F.Image.Implements D π
        module Verified (ok : Required) where
          open Total.Companion π ok public
          private
            mapped = F.Image.term D π

          -- Keep the two endpoints and the witness separate after
          -- redirection, just as they were checked before it.
          retyped : Has miss Γ (mapped left-end) carrier ×
            Has miss Γ (mapped right-end) carrier × Has miss Γ (mapped witness) carrier
          retyped = preserves-typing (Typed.lhs-ok typed) , preserves-typing (Typed.rhs-ok typed) ,
            preserves-typing (Typed.witness-ok typed)

      -- The three comparisons are intentionally separate. Agreement of
      -- the endpoints alone cannot type an arbitrary refl argument.
      report = observation lhs , observation rhs , observation refl-argument ,
        accepts (compare lhs rhs) , accepts (compare lhs refl-argument) ,
        accepts (compare rhs refl-argument)
    open Evidence public

    run-checked : Typed → ℕ → Choice Evidence
    run-checked t fuel = do
      l ← execute fuel (start left-end)
      r ← execute fuel (start right-end)
      z ← execute fuel (start witness)
      hit (checked t l r z)

    replay : ℕ → Choice Evidence
    replay fuel = then-match typecheck λ t → run-checked t fuel

    verify : ∀ fuel → Witness (replay fuel) → Evidence
    verify fuel = extract (replay fuel)

    module Leaf = Goal (start left-end) (start right-end) (start witness)
    open Leaf public using (Claim)

    -- A suspended left endpoint is incompatible with returned data
    -- or a suspended witness with a distinct residual state.
    blocked : ℕ → Choice (Typed × (¬ Claim))
    blocked fuel = do
      t ← typecheck
      bad ← Leaf.obstructed position? fuel
      hit (t , bad)

    blocked-left : ∀ fuel → Witness (blocked fuel) → ¬ Claim
    blocked-left fuel p = snd (extract (blocked fuel) p)

    decide : Evidence → Dec Claim
    decide e = Leaf.decide (lhs e) (rhs e) (refl-argument e)

    accept : ∀ e → accepts (decide e) ≡ true → Claim
    accept e with decide e
    ... | yes p = λ _ → p
    ... | no _ = λ ()

    reject : ∀ e → accepts (decide e) ≡ false → ¬ Claim
    reject e with decide e
    ... | yes _ = λ ()
    ... | no p = λ _ → p

  open AtInputs (Query.ρ question) public

  -- This quantifies over related data, excluding the neutral slots
  -- used by the open judgment above. The converse need not hold.
  Pointwise : Set
  Pointwise = ∀ ρ → Rank.Envs D (Rank.base D) Γ ρ ρ → AtInputs.Claim ρ

  -- Operational Id test by weak-head reduction of the actual arguments.
  -- It knows neither the materialized outputs nor their asserted codes.
  module Head where
    open W D using (Reads)
    open S D using (inputs; demand; agrees)

    evaluates : Term → Value → Set
    evaluates t = Reads (W.run D t (fst (inputs (Query.ρ question))))

    holds : Set
    holds = Σ Value λ v → evaluates left-end v × evaluates right-end v × evaluates witness v

    sound : Evidence → Claim → holds
    sound e (p , q) =
      let l = lhs e
          r = rhs e
          z = refl-argument e
          env = snd (inputs (Query.ρ question))
          eq = λ {t} (a : Run (start t)) →
            Endpoints.reflects (path a) (path z) (snd (output a)) (snd (output z))
      in value z ,
         subst (evaluates left-end) (eq l p) (demand (path l) (output l) env) ,
         subst (evaluates right-end) (eq r q) (demand (path r) (output r) env) ,
         demand (path z) (output z) env

    complete : Evidence → holds → Claim
    complete e (v , p , q , w) =
      let l = lhs e
          r = rhs e
          z = refl-argument e
          env = snd (inputs (Query.ρ question))
          witness-eq = agrees (path z) (output z) env w
          agree = λ {t} (a : Run (start t)) (h : evaluates t v) →
            Endpoints.agrees (path a) (path z) (snd (output a)) (snd (output z))
              (trans (agrees (path a) (output a) env h) (sym witness-eq))
      in agree l p , agree r q
