{-# OPTIONS --safe --without-K #-}

-- In Id A l r, a recursive application returns Id A (l xs) (r xs).
-- Refl is the special case with the same operand on both sides.
-- The first index drives the ordered evaluator. Its conversion alone
-- cannot certify an Id application, even if every probe agrees.
open import Foundation
open import Data.Dickson using (Fin)
open import Inference.Program.Syntax
open import Inference.Program.Flow using (Table)
import Inference.Program.Arms as Arms
import Inference.Program.Iteration as Iteration
import Inference.Program.Transparency as Visibility
import Inference.Program.Returns as Returns
import Inference.Program.Replay as R

module Inference.Program.Identity {m : ℕ} (D : Language.Program (Fin m))
    (direct : Table m) (problem : R.Query m)
    (plan : Returns.Shape (Fin m) (R.Query.witness problem)) (boundary : Visibility.Access D) where

open Language (Fin m)
open R.Query problem using (types; carrier; left-end; right-end; witness; Γ)
open import Inference.Program.Machine D using (run; _▷_)
open import Inference.Program.Check D direct using (check-at)
open import Evidence.Decision using (Witness; extract)
open import Data.Decision using (All; position?)
import Inference.Program.Substitution D as S
import Inference.Program.Execution D as E
open Visibility.Access boundary using (module Read)

projection = R.query types carrier left-end left-end witness
module Recursion = Iteration D direct projection plan boundary
private module Caller = Arms.For.Client D direct problem plan boundary
open Caller public using (module Probe; module Written)
module Source = Recursion.Client.Local
open import Inference.Program.Opening D direct projection using (Leaf; module Leaf; module Scope; module Checks)
import Inference.Program.Reentry D direct projection boundary as Reentry

private
  _>>=_ = then-match
  type-right = check-at miss Γ right-end carrier

module Sites (n : ℕ) (opened : Witness (Source.source n)) (ok : Witness type-right) where
  module Left = Source.AtLeaf
  module Body = Source.Sites n opened
  open Body public using (leaves; paths; positions; applications)
  typed : R.Review.Typed m D direct problem
  typed = R.with-right m Body.typed (extract type-right ok)
  module Right = Reentry.Endpoint Body.typed right-end (R.Review.Typed.rhs-ok typed)
  open Right using (question; module Index)

  private
    judge : ∀ c → ℕ → Choice (Dec (Left.Left c) × Dec (Right.Claim c))
    judge c fuel = do
      p , _ ← Left.examine c position? fuel
      q ← Right.examine c fuel
      hit (p , q)

  module Log = Checks Left.Left Right.Claim judge
  open Log public using (failed-path; failed-report; refute)
  open Log.AtSites n leaves public using (Converted; verify; reject; report)

  -- A step may add fresh slots for suspended arguments. The two sides
  -- can be instantiated independently. At an actual recursive call,
  -- ArgumentsAt.instantiate supplies the extension of the same caller.
  module Entry (c : Leaf) (w : Witness (question c)) where
    private
      second = extract (question c) w
    module X = Left c
    module Y = Index.J second
    module Result = Read.Identity X.normalized-left Y.normalized-left X.normalized-value Y.normalized-value

    module After (σ τ : ℕ → Value) k = E.Identity
      (S.plug σ k X.lhs)
      (S.plug τ k (run right-end (Scope.inputs (Index.scope second)) ▷ []))
      (S.plug σ k X.arg)
      (S.plug τ k (run (Index.operand second) (Index.actuals second) ▷ []))

    under : Result.Result → ∀ σ τ k → X.Required σ → Y.Required τ → After.Result σ τ k
    under h σ τ k u v =
      let p , q = Result.indices h
      in After.application σ τ k
        (fst (X.commutes (p , p) σ k u) , fst (Y.commutes (q , q) τ k v))

  module Return where
    Checked = All (λ c → Σ (Witness (question c)) (Entry.Result.Result c)) leaves

    build : Converted → Checked
    build h {c} i = let p , w , q = h i in w , Entry.Result.application c w (p , q)

    recover : Checked → Converted
    recover h {c} i = let w , eq = h i
                          p , q = Entry.Result.indices c w eq
                      in p , w , q

    denied : Log.Prefix leaves → ¬ Checked
    denied p h = refute p (recover h)

    substitute : (h : Checked) → ∀ {c} (i : At c leaves) → ∀ σ τ k →
      Left.Required c σ → Entry.Y.Required c (fst (h i)) τ → Entry.After.Result c (fst (h i)) σ τ k
    substitute h {c} i = Entry.under c (fst (h i)) (snd (h i))

  -- Use the two projections of this very derivation. There is no
  -- second search for a favorable comparison after execution.
  declaration : Return.Checked → Recursion.Client.Checked
  declaration h = Recursion.Client.checked n opened λ i → let p = fst (Return.recover h i) in p , p

  other-end : Return.Checked → All Right.Claim leaves
  other-end h i = snd (Return.recover h i)
