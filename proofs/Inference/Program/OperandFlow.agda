{-# OPTIONS --safe --without-K #-}

-- Project each captured call back to its occurrence inside a supplied
-- function. Columns are the bound index, its dependent fields (padded
-- to the declaration width), and the saved closure. A rebuilt field
-- has no origin. A call to a saved operation descends to the old
-- environment even when all of the fields are rebuilt.
open import Foundation
open import Data.Dickson using (Fin)
open import Inference.Program.Syntax
open import Inference.Program.Flow using (Table; Matrix; position)
import Inference.Program.Returns as R
import Inference.Program.Operands as O

module Inference.Program.OperandFlow {m : ℕ} (D : Language.Program (Fin m)) (direct : Table m)
  {t : Language.Term (Fin m)} (s : O.Signature) (plan : R.Shape (Fin m) t) where

open import Agda.Builtin.Nat using () renaming (_-_ to _∸_)
open import Data.Matrix using (tabulate)
open import Evidence.Decision using (nat?)
import Inference.Program.Capture D direct as Capture
open R (Fin m) using (Action; emit; recur; unread; Label; labels)

private
  closure = suc (O.count s)
  width = suc closure
  Entry = Choice (ℕ × Matrix width)

  copy : ℕ → ℕ → Grade
  copy i j with nat? i j
  ... | yes _ = weak
  ... | no _ = unknown

  link : ℕ → Choice O.Expr → Grade
  link i (hit (O.arg k)) = copy i (suc k)
  link _ _ = unknown

  grade : O.Pull → List O.Expr → ℕ → ℕ → Grade
  grade a ts i j with nat? j closure
  ... | yes _ with nat? i closure
  ...   | yes _ = strong
  ...   | no _ = unknown
  grade O.inherit ts i zero | no _ = copy i 0
  grade O.constant ts i zero | no _ = unknown
  grade a ts i (suc j) | no _ = link i (O.at ts j)

  saved : Choice O.Pull → ℕ → List O.Expr → Entry
  saved miss _ _ = miss
  saved (hit a) j ts = hit (j , tabulate λ i → tabulate λ k → grade a ts (position i) (position k))

  mutual
    term : Choice O.Pull → O.Expr → List Entry
    term b (O.use j ts) = saved b (O.callback s ∸ j) ts ∷ terms b ts
    term _ _ = []

    terms : Choice O.Pull → List O.Expr → List Entry
    terms _ [] = []
    terms b (t ∷ ts) = term b t ++ terms b ts

  bodies : O.Pull → List O.Body → List Entry
  bodies a [] = []
  bodies a (O.ref _ ∷ bs) = bodies a bs
  bodies a (O.lambda t ∷ bs) = term (hit a) t ++ bodies a bs

  -- In [i => F(n)] the captured F comes from the implicit group
  -- before the explicit data and operations. The saved n cannot
  -- contribute a weak link from a freshly bound i.
  hidden : O.Pull → ℕ → ℕ → List O.FamilyBody → List Entry
  hidden a inputs j [] = []
  hidden a inputs j (O.named _ ∷ rest) = hidden a inputs (suc j) rest
  hidden a inputs j (O.computed ts ∷ rest) =
    saved (hit a) (inputs + O.width s + (O.count s ∸ j)) ts ∷
    (terms (hit a) ts ++ hidden a inputs (suc j) rest)

  families : O.Families → ℕ → List Entry
  families O.retain inputs = []
  families (O.redirect a rows) inputs = hidden a inputs 0 rows

  sites : Action → List Entry
  sites emit = miss ∷ []
  sites (recur args (O.supply u ts bs)) =
    families u (length args) ++ terms miss ts ++ bodies (O.leading u) bs
  sites _ = []

  collect : List Label → List Entry
  collect [] = []
  collect (p ∷ ps) = sites (fst (snd p)) ++ collect ps

  calls = collect (labels [] plan)
  slot : Entry → Choice ℕ
  slot miss = miss
  slot (hit (j , _)) = hit j

report = map slot calls

record Source (observed : Matrix width) : Set where
  constructor source
  field
    ordinal parameter : ℕ
    located : O.at calls ordinal ≡ hit (hit (parameter , observed))

open Capture.Component Source public using (Edge; edge; module Edge) renaming (module Order to Cycle)
