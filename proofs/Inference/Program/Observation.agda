{-# OPTIONS --safe --without-K #-}

-- Compare an independent checker observation with the derivation at
-- the selected leaf. Positions, classifiers and the first failing
-- conversion are observable separately. A missing check is not a no.
open import Inference.Program.Syntax

module Inference.Program.Observation {Name : Set} (D : Language.Program Name) where

open import Foundation
open Language Name hiding (body; result; domains)
open import Data.Decision using (accepts)
open import Inference.Program.Motive D
open T using (Code)

data Visit : Set where
  argument : Value → Code → Code → Bool → Visit
  result : Value → Env → Code → Code → Bool → Visit

record Report : Set where
  constructor report
  field
    route : List ℕ
    subject : Code
    classifiers : List Code
    locals : List (Value × Code)
    checks : List Visit
    success : Bool

private
  _>>=_ = then-match

  -- The last visit records both callee and operands. A bad operand
  -- stops inference before a checked application can exist.
  visits : Value → Env → Code → Code → Env → List Code → List Code → Choice (List Visit)
  visits f args a b [] [] [] = hit (result f args a b (accepts (T.codes a b)) ∷ [])
  visits f args a b (x ∷ xs) (s ∷ ss) (t ∷ ts) with T.codes s t
  ... | no _ = hit (argument x s t false ∷ [])
  ... | yes _ = do
    es ← visits f args a b xs ss ts
    hit (argument x s t true ∷ es)
  visits _ _ _ _ _ _ _ = miss

  classify : (Code → Choice Code) → List Code → Choice (List Code)
  classify infer [] = hit []
  classify infer (x ∷ xs) = do
    t ← infer x
    ts ← classify infer xs
    hit (t ∷ ts)

  bindings : List Code → Env → Choice (List (Value × Code))
  bindings ts [] = hit []
  bindings ts (neutral i ∷ xs) = do
    t ← T.lookup i ts
    rest ← bindings ts xs
    hit ((neutral i , t) ∷ rest)
  bindings _ _ = miss

module Compare {fuel} {q : Source} {c : Constructor} (s : Review.Site fuel q c) where
  open Review.Site s hiding (bindings)

  -- The projection exported by Rust currently covers ordinary explicit
  -- argument lists. The call judgment also handles implicit arguments.
  trace : Choice (List Visit)
  trace with T.implicit callee
  ... | _ ∷ _ = miss
  ... | [] = do
    _ , ts ← Sp.specialize (T.prefix [] []) (T.telescope callee) operands
    ss ← classify infer operands
    t ← T.inst [] operands (T.result callee)
    visits operator arguments t expected arguments ss ts

  record Agrees (r : Report) : Set where
    constructor agrees
    field
      chosen : path ≡ Report.route r
      discriminant : scrutinee ≡ Report.subject r
      telescope : domains ≡ Report.classifiers r
      lexical : locals ≡ map fst (Report.locals r) ++ Review.caller fuel q c
      typed : bindings domains (map fst (Report.locals r)) ≡ hit (Report.locals r)
      calls : trace ≡ hit (Report.checks r)
      decision : verdict ≡ Report.success r

    -- The verdict is justified by the call solver, independently of
    -- the pointwise equality tests used in the diagnostic trace.
    proof : Report.success r ≡ true → Check.Derivation
    proof e = accept (trans decision e)

    refutation : Report.success r ≡ false → ¬ Check.Derivation
    refutation e = reject (trans decision e)
