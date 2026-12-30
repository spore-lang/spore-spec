{-# OPTIONS --safe --without-K #-}

-- Bridge used by the type-checker's test-only source/image reader.
-- Inputs contain raw syntax and projected graph cells, never typing
-- proofs, proof terms for decrease, or a hand-supplied evaluation.
open import Foundation using (ℕ)

module Inference.Program.Replay (m : ℕ) where

open Foundation public
open import Data.Dickson public using (Fin; first; more)
open import Inference.Program.Syntax public
open import Inference.Program.Flow public using (Table; cell; saturate)

open Language (Fin m) public
open import Evidence.Decision using (Witness; extract)
open import Data.Decision using (accepts)
open import Data.WellFounded using (WF; Acc; no-chain)
open import Inference.Program.Flow using (module Edges)
import Inference.Program.Rank as Rank
import Inference.Program.Forwarding as F
open import Inference.Program.Patterns using (Context)
import Inference.Program.Machine as Machine
import Inference.Program.Execution as E
import Inference.Program.Simulation as S
import Inference.Program.Demand as W
import Inference.Program.Typing as T
import Inference.Program.Check as C
import Inference.Program.Decision as A
import Inference.Program.Conversion as V
import Inference.Unfolding as U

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
  Γ = map (λ a → a , unknown) types

  ρ : Env
  ρ = locals 0 types

-- A projected weak self-edge refutes this termination argument even
-- when every body passed typing. It need not witness divergence of
-- the source program. The control graph can be an overapproximation.
module Loop (D : Program) (direct : Table m) (f : Fin m) where
  open Edges direct
  open Rank D
  open Calls direct
  open C D direct
  open T D direct

  bodies : Witness definitions → Definitions
  bodies = extract definitions

  stalled : Edge f f weak → ∀ x y → Related (input (D f)) x y →
    ¬ Acc Call (f , mark (input (D f)) x y)
  stalled e x y r h = no-chain (λ _ → f , mark (input (D f)) x y) h
    (λ _ → accessible (input (D f)) r , weak , e , refl)

  fails : Edge f f weak → ¬ WF Call
  fails e wf = no-chain (λ _ → f , base) (wf _)
    (λ _ → accessible unit trivial , weak , e , refl)

module Review (D : Program) (direct : Table m) (question : Query) where
  open Query question hiding (ρ)
  open Rank.Calls D direct
  open T D direct
  open C D direct
  open Machine D using (run; _▷_)
  open E D
  open V D using (module Def; module Endpoints)

  Typed : Set
  Typed = Definitions × WF Call × Has miss Γ left-end carrier ×
    Has miss Γ right-end carrier × Has miss Γ witness carrier

  private
    _>>=_ = then-match

  typecheck : Choice Typed
  typecheck = do
    defs ← definitions
    wf ← Close.terminate (saturate direct)
    l ← check-at miss Γ left-end carrier
    r ← check-at miss Γ right-end carrier
    z ← check-at miss Γ witness carrier
    hit (defs , wf , l , r , z)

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

      module Total = A.Checked D direct (fst typed) (fst (snd typed))

      -- The same observed definitions can also certify a whole family
      -- of calls, independently of the chosen example or its run.
      module Redirect (target : Fin m → Fin m) where
        π = F.redirect target true
        Required = F.Image.Implements D π
        module Verified (ok : Required) = Total.Companion π ok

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

    Claim : Set
    Claim = Def.Converts (U.call (start left-end)) (U.call (start witness)) ×
            Def.Converts (U.call (start right-end)) (U.call (start witness))

    -- A blocked literal cannot silently choose a later row. If the
    -- witness is data, conversion would force the blocked left endpoint
    -- to return data as well.
    blocked : ℕ → Choice (Typed × (¬ Claim))
    blocked fuel = do
      t ← typecheck
      s ← suspend fuel (start left-end)
      z ← execute fuel (start witness)
      hit (t , λ e → apart s z (fst e))

    blocked-left : ∀ fuel → Witness (blocked fuel) → ¬ Claim
    blocked-left fuel p = snd (extract (blocked fuel) p)

    decide : Evidence → Dec Claim
    decide e = Data.Decision.both (compare (lhs e) (refl-argument e)) (compare (rhs e) (refl-argument e))

    accept : ∀ e → accepts (decide e) ≡ true → Claim
    accept e with decide e
    ... | yes p = λ _ → p
    ... | no _ = λ ()

    reject : ∀ e → accepts (decide e) ≡ false → ¬ Claim
    reject e with decide e
    ... | yes _ = λ ()
    ... | no p = λ _ → p

  open AtInputs (Query.ρ question) public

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
