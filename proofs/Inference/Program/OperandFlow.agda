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
import Inference.Program.Branch as B

module Inference.Program.OperandFlow {m : ℕ} (D : Language.Program (Fin m)) (direct : Table m)
  {t : Language.Term (Fin m)} (s : O.Signature) (plan : R.Shape (Fin m) t) where

open import Agda.Builtin.Nat using () renaming (_-_ to _∸_)
open import Data.Matrix using (tabulate)
open import Evidence.Decision using (nat?)
import Inference.Program.Capture D direct as Capture
open R (Fin m) using (Action; emit; recur; unread; Label; labels) renaming (block to staged)

private
  -- Pad to the widest declared prefix. A callback can take the
  -- returned value as well as the fields in its result family.
  widest : ℕ → List O.Operation → ℕ
  widest n [] = n
  widest n (g ∷ gs) with O.fits (O.arity g) n
  ... | yes _ = widest n gs
  ... | no _ = widest (O.arity g) gs

  closure = suc (widest (O.last-family s) (O.operations s))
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

  Inside = ℕ → List Entry
  outside : Inside
  outside _ = []

  mutual
    term : Choice O.Pull → Inside → O.Expr → List Entry
    term b inside (O.use j ts) = saved b (O.callback s ∸ j) ts ∷ terms b inside ts
    term _ inside (O.saved i) = inside i
    term _ _ _ = []

    terms : Choice O.Pull → Inside → List O.Expr → List Entry
    terms _ _ [] = []
    terms b inside (t ∷ ts) = term b inside t ++ terms b inside ts

  bodies : O.Pull → List O.Body → List Entry
  bodies a [] = []
  bodies a (O.ref _ ∷ bs) = bodies a bs
  bodies a (O.lambda t ∷ bs) = term (hit a) outside t ++ bodies a bs

  -- In [i => F(n)] the captured F comes from the implicit group
  -- before the explicit data and operations. The saved n cannot
  -- contribute a weak link from a freshly bound i.
  hidden : O.Pull → ℕ → ℕ → List O.FamilyBody → List Entry
  hidden a inputs j [] = []
  hidden a inputs j (O.named _ ∷ rest) = hidden a inputs (suc j) rest
  hidden a inputs j (O.computed ts ∷ rest) =
    saved (hit a) (inputs + O.width s + (O.last-family s ∸ j)) ts ∷
    (terms (hit a) outside ts ++ hidden a inputs (suc j) rest)

  families : O.Families → ℕ → List Entry
  families O.retain inputs = []
  families (O.redirect a rows) inputs = hidden a inputs 0 rows

  -- Termination records local heads in source preorder. The
  -- inserted call may sit below several enclosing applications.
  position-calls : O.Continuation → List Entry → List Entry
  position-calls O.forward rec = rec
  position-calls (O.resume us t) rec = rec ++ terms miss outside (us ++ (t ∷ []))
  position-calls (O.inline us t) rec = terms miss (λ { zero → rec ; (suc _) → [] }) (us ++ (t ∷ []))

  open Language (Fin m) using (Term; Rows; Tests; var; put; inject; grow; app; lam; let-in; invoke; match; end; arm; done; check)

  -- Applications inside data operands (e.g. a W constructor's
  -- next(true)) have their own lexical sites before the dependent
  -- fields. They never license a closure edge for the transfer.
  mutual
    data-term : Term → List Entry
    data-term (app (var _) x) = miss ∷ data-term x
    data-term (app f x) = data-term f ++ data-term x
    data-term (put _ l r) = data-term l ++ data-term r
    data-term (inject _ _ x) = data-term x
    data-term (grow _ _ _ x) = data-term x
    data-term (lam _ x) = data-term x
    data-term (let-in v b) = data-term v ++ data-term b
    data-term (invoke _ xs) = data-terms xs
    data-term (match x rs) = data-term x ++ data-rows rs
    data-term _ = []

    data-terms : List Term → List Entry
    data-terms [] = []
    data-terms (x ∷ xs) = data-term x ++ data-terms xs

    data-rows : Rows → List Entry
    data-rows end = []
    data-rows (arm _ gs t rs) = guards gs ++ data-term t ++ data-rows rs

    guards : Tests → List Entry
    guards done = []
    guards (check _ t gs) = data-term t ++ guards gs

  transfer : List Term → O.Change → List Entry
  transfer args O.preserve = data-terms args
  transfer args (O.provide u ts bs k) =
    position-calls k (families u (length args) ++ data-terms args ++ terms miss outside ts ++ bodies (O.leading u) bs)

  -- Restore inline request sites at the precise saved slots before
  -- projecting the checker's preorder. Their terms are checked in
  -- left-to-right argument order, and never duplicated at the end.
  put-at : ℕ → List Entry → Inside → Inside
  put-at i xs old j with nat? i j
  ... | yes _ = xs
  ... | no _ = old j

  block : ℕ → Inside → B.Code Term → List Entry
  block n inside (B.give t) = term miss inside t
  block _ _ B.nothing = []
  block _ _ (B.give-sum _) = []
  block n _ (B.bind-from _ _ _ l r b) = term miss outside l ++ term miss outside r ++ block (suc n) outside b
  block n _ (B.embedded args c (B.give-sum _)) = transfer args c
  block n inside (B.define t b) = term miss inside t ++ block (suc n) outside b
  block n _ (B.ask args c b) = transfer args c ++ block (suc n) outside b
  block n _ (B.repeat-at _ args c b) = transfer args c ++ block (suc n) outside b
  block n inside (B.embedded args c b) = block (suc n) (put-at n (transfer args c) inside) b
  block _ _ (B.inspect-from _ _ _ l r) = block 0 outside l ++ block 0 outside r

  sites : Action → List Entry
  sites emit = miss ∷ []
  sites (recur args c) = transfer args c
  sites (staged b) = block 0 outside b
  sites (unread _) = []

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
