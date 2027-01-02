{-# OPTIONS --safe --without-K #-}

-- A sufficient check for folds decreasing on their first argument.
-- Every position must support this matrix, including requests in a
-- branch skipped by all supplied examples. Other columns make no
-- claims. The compiler's own matrices are checked separately.
module Inference.Program.SourceCertificate where

open import Foundation
open import Evidence.Decision using (Choice; hit; miss; Witness; extract; then-match)
open import Inference.Program.Replay 0 using (Fin; first; more; Matrix; Program; declarations; table-for)
import Data.Matrix as M
open import Inference.Program.SourceTokens using (String)
open import Inference.Program.BranchSource using (read; module File)
import Inference.Program.Transparency as Visibility
import Inference.Program.Iteration as Iteration

private
  bodies : Program
  bodies ()

  calls : Fin 0 → Fin 0 → List (Matrix 0)
  calls ()

  _>>=_ = then-match

  success : ∀ {A : Set} (t : Choice A) → Choice (Witness t)
  success miss = miss
  success (hit _) = hit tt

  column : ∀ {n} → Fin n → Fin n → M.Grade
  column first first = M.strong
  column _ _ = M.unknown

group = declarations bodies
edges = table-for group calls

module From (text : String) (parsed : Witness (read text)) where
  module Input = File text parsed
  open Input using (query′; layout; signature; mode; module Blocks)
  module Rules = Iteration group edges query′ layout (Visibility.unrestricted group)
  open Rules using (module Client)
  private
    style = Rules.dependent signature
    matrix : Matrix (Rules.width style)
    matrix = M.tabulate (λ i → M.tabulate (column i))

  -- An allowance only limits the search for local conversion proofs.
  -- Neither the number of calls nor the size of later inputs is fixed.
  declaration : ℕ → Choice Client.Checked
  declaration n = do
    ok ← success (Client.Local.source n)
    let module Sites = Client.Local.Sites n ok
    conversions ← success (Client.Local.check-all n Sites.leaves)
    hit (Client.checked n ok (Sites.verify conversions))

  module Transfers (d : Client.Checked) where
    module Flow = Rules.Check d style (matrix ∷ [])
    module Sites = Flow.Branches signature mode refl

  record Certificate : Set where
    no-eta-equality
    constructor certified
    field
      checked : Client.Checked
    open Transfers checked
    field
      local : Witness Sites.checks
      strict : Witness Flow.decreases
    open Sites.Accepted local strict public using (typed; formed; execute)
    module Semantics = Input.Accepted group typed
    module Given = Semantics.Given execute
    module Compared = Semantics.Compared execute

  verify : ℕ → Choice Certificate
  verify n = do
    d ← declaration n
    let open Transfers d
    local ← success Sites.checks
    strict ← success Flow.decreases
    hit (certified d local strict)

-- The executable entry point has only source text and a search
-- allowance as inputs. No program, matrix or result is supplied.
check : ∀ text → ℕ → Choice (Σ (Witness (read text)) (From.Certificate text))
check text n = do
  ok ← success (read text)
  d ← From.verify text ok n
  hit (ok , d)

module Proven (text : String) (n : ℕ) (ok : Witness (check text n)) where
  private
    evidence = extract (check text n) ok
  module Input = File text (fst evidence)
  open From.Certificate (snd evidence) public
