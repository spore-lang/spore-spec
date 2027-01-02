{-# OPTIONS --safe --without-K #-}

-- The two requests run in declaration order. The two matches then
-- open the results in the opposite order. This test uses no export.
module Inference.Program.SourceExamples where

open import Foundation
open import Agda.Builtin.String using (String; primStringAppend)
open import Evidence.Decision using (hit; miss)
open import Inference.Program.Replay 0 using (pack; item; none; lit; pos)
open import Inference.Program.BranchSource using (read)
open import Inference.Program.SourceCertificate using (group; edges; module Proven)
open import Inference.Program.BranchRun using (enter; child; selected)
import Inference.Program.Operands as O
import Inference.Program.Family as Family

private
  infixr 6 _<>_
  _<>_ = primStringAppend

  fold : String → String → String
  fold opening body =
    opening <> "u> visit[C: Int -> Type@<u>](" <>
    "xs: List[Int], n: Int, join: (i: Int, l: C(i), r: C(i)) -> C(i)," <>
    "alt: (i: Int) -> C(i), seed: (i: Int) -> C(i),) -> Option[C(n)] {" <>
    "match xs { List[Int].Empty {} => Option[C(n)].Some { value: seed(n) }," <>
    "List[Int].Item { rest: let tail, ... } => " <> body <> ", } }"

  calls = "let x = visit[C](tail, n, join, alt, seed);" <>
          "let y = visit[C](tail, n, join, seed, alt);"

  rows = "match y { Option[C(n)].None {} => x," <>
         "Option[C(n)].Some { value: let b } => match x {" <>
         "Option[C(n)].Some { value: let a } => Option[C(n)].Some { value: join(n, a, b) }," <>
         "Option[C(n)].None {} => y, }, }"

  block = "{" <> calls <> rows <> "}"

module Proof = Proven (fold "fn@<" block) 128 tt

private
  root = pack item (lit (pos 7)) none ∷ lit (pos 1) ∷ []
  tail = none ∷ lit (pos 1) ∷ []
  module Inputs = Family.Sample group edges Proof.Input.query′ root
  module Example = Proof.Given (Inputs.assigned tt)

answer : Example.actual ≡ hit (O.use 0 (O.use 2 [] ∷ O.use 1 [] ∷ []))
answer = refl

order : Example.events ≡
  enter ([] , (1 ∷ []) , root) ∷
  enter ((((1 ∷ []) , []) ∷ []) , (0 ∷ []) , tail) ∷ child [] (hit (O.use 2 [])) ∷
  enter ((((1 ∷ []) , (0 ∷ [])) ∷ []) , (0 ∷ []) , tail) ∷ child [] (hit (O.use 1 [])) ∷
  selected 1 1 ∷ selected 0 0 ∷ []
order = refl

-- Recognition must fail before any typing or termination search.
bare-let : read (fold "fn@<" (calls <> rows)) ≡ miss
bare-let = refl

split-token : read (fold "fn@ <" block) ≡ miss
split-token = refl

trailing : read (fold "fn@<" block <> " other") ≡ miss
trailing = refl
