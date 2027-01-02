{-# OPTIONS --safe --without-K #-}

-- Start at the concrete text, without a name or syntax table from
-- the compiler. The text reader fixes all three indices of the
-- existing block theorem: the data query, its layout and the family
-- telescope (including the return mode).
module Inference.Program.BranchSource where

open import Foundation
open import Evidence.Decision using (Choice; hit; miss; Witness; extract; hit-injective)
open import Inference.Program.SourceTokens
import Inference.Program.SourceTelescope as Header
import Inference.Program.SourceData as D
import Inference.Program.SourceBlock as Body
open import Inference.Program.Replay 0 using
  (Fin; Term; Query; query; int; var; match; Rows; arm; end)
import Inference.Program.Branch as B
import Inference.Program.Operands as O
import Inference.Program.Returns as Returns
import Inference.Program.CallTrace as History
import Inference.Program.BranchInvocation as Invocation
import Inference.Program.Rank as Rank
open import Inference.Program.Syntax using (module Language)
open Language (Fin 0) using (Program; Value)
module Positions = Returns (Fin 0)

record Source : Set where
  constructor projected
  field
    problem : Query
    signature : O.Signature
    mode : B.Mode
    layout : Positions.Shape (Query.witness problem)

private
  -- Read the dependent tree in lockstep with the data eliminator.
  -- Every row introduces its own prefix of pattern variables, shifting
  -- both the recursive inputs and the index of the returned value.
  alternatives : ℕ → Header.Head → Parser (Σ Rows Positions.Branches)
  alternatives zero _ = fail
  alternatives (suc k) h = ahead "}" >>= rows
    where
    c = Header.Head.columns h
    rows : Bool → Parser (Σ Rows Positions.Branches)
    rows true = expect "}" >> return (end , Positions.end′)
    rows false = do
      p , guards , bs ← D.row c (Header.Head.reserved h)
      code ← Body.read h bs k
      expect ","
      rest , actions ← alternatives k h
      let answer = var (D.width bs + D.Columns.index c)
      return (arm p guards answer rest , Positions.row (Positions.returning code) actions)

  program : ℕ → Parser Source
  program k = do
    h ← Header.read k
    phrase "{ match xs {"
    false ← ahead "}" where true → fail
    rs , actions ← alternatives k h
    expect "}"
    let c = Header.Head.columns h
        n = var (D.Columns.index c)
        q = query (D.Columns.types c) int n n (match (var 0) rs)
    return (projected q (Header.Head.signature h) (Header.Head.mode h) (Positions.split actions))

read : String → Choice Source
read = complete program

-- A comparison against independently projected compiler evidence
-- must exhibit the very same problem and typed layout.
unique : ∀ text {x y} → read text ≡ hit x → read text ≡ hit y → x ≡ y
unique text p q = hit-injective (trans (sym p) q)

module File (text : String) (present : Witness (read text)) where
  source = extract (read text) present
  open Source source public renaming (problem to query′)
  module Blocks = Positions.Blocks signature mode layout

  -- When the implementation rejects partway through the declaration,
  -- specialize its universal negative evidence to this file. Unread
  -- operands carry their original leaf and argument positions.
  action : ℕ → Positions.Action
  action i with O.at (Positions.labels [] layout) i
  ... | hit (_ , a , _) = a
  ... | miss = Positions.emit

  private
    arguments : B.Code Term → List Term
    arguments (B.request _ ts _ k) = ts ++ arguments k
    arguments (B.define _ k) = arguments k
    arguments (B.inspect-from _ _ _ l r) = arguments l ++ arguments r
    arguments (B.bind-from _ _ _ _ _ k) = arguments k
    arguments _ = []

  unseen : ℕ → ℕ → Term
  unseen i j with action i
  ... | Positions.block k = O.get (var 0) (arguments k) j
  ... | _ = var 0

  -- These judgments are fixed by text before looking at a proposed
  -- proof. A false negative cannot coexist with a valid certificate.
  checked : Witness Blocks.inspect → Blocks.Typed
  checked = extract Blocks.inspect

  contradiction : ∀ {fault} → Blocks.failure ≡ hit fault → ¬ Blocks.Typed
  contradiction = Blocks.refute _

  -- Missing evidence (e.g. an unsupported operation) is distinct
  -- from a checked typing error.
  denied : Witness Blocks.failure → ¬ Blocks.Typed
  denied p = contradiction (found Blocks.failure p)
    where
    found : ∀ {A : Set} (m : Choice A) (q : Witness m) → m ≡ hit (extract m q)
    found (hit _) _ = refl

  module Accepted (D : Program) (valid : Blocks.Typed) where
    open Rank D using (Envs; base)
    private
      module H = History D query′ layout
      module I = Invocation D query′ layout signature mode (fst valid)

    Execution = ∀ {ρ ξ} → Envs base (Query.Γ query′) ρ ξ →
      Σ Value λ v → H.Tree signature mode (Query.right-end query′) v ρ

    -- All compatible arguments and later substitutions use the same
    -- proof as an ordinary branch replay. No separate evaluator here.
    module Given (execute : Execution) {ρ ξ} (h : Envs base (Query.Γ query′) ρ ξ) where
      index = fst (execute h)
      history = snd (execute h)
      open I.Applied history public

    module Compared (execute other : Execution) {ρ ξ} (h : Envs base (Query.Γ query′) ρ ξ) where
      open Given execute h

      same-index : index ≡ Given.index other h
      same-index = H.index-unique history (snd (other h))

      same-answer : actual ≡ Given.actual other h
      same-answer = cong fst (same-source (snd (other h)))

      same-events : events ≡ Given.events other h
      same-events = cong snd (same-source (snd (other h)))
