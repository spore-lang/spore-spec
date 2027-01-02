{-# OPTIONS --safe --without-K #-}

-- A closed fragment of declarations, read independently of the Rust
-- AST. A result is a family at the leading integer, optionally
-- wrapped in an empty-or-payload sum. In this part of the grammar family
-- arguments use a literal prefix. The operation profile may repeat or
-- skip domains. A declaration never accepts an annotation by erasing it.
module Inference.Program.SourceTelescope where

open import Foundation
open import Evidence.Decision using (Choice; hit; miss; nat?)
open import Inference.Program.SourceTokens
import Inference.Program.Branch as B
import Inference.Program.SourceData as D
import Inference.Program.Operands as O
import Inference.Program.SourceOperands as E

record Head : Set where
  constructor header
  field
    columns : D.Columns
    names fields functions : Words
    signature : O.Signature
    mode : B.Mode

  reserved = D.Columns.names columns ++ fields ++ functions
  labels = D.Columns.constructors columns
  owner = D.Columns.owner columns

private
  record Prefix : Set where
    constructor telescope
    field
      names : Words
      arities : List ℕ

  -- Parenthesized parameters have explicit names, also used when
  -- checking the prefix inside each subsequent family application.
  record Params : Set where
    constructor params
    field
      index : String
      names : Words
      domains : List ℕ

  empty : Prefix
  empty = telescope [] []

  sequential : ℕ → List ℕ → Bool
  sequential _ [] = true
  sequential i (j ∷ js) with nat? i j
  ... | yes _ = sequential (suc i) js
  ... | no _ = false

  profile : List ℕ → O.Domains
  profile js with sequential 0 js
  ... | true = O.sequential
  ... | false = O.listed js

  levels : ℕ → Words → Parser Words
  levels zero _ = fail
  levels (suc k) ns = do
    n ← local ns
    let more = ns ++ (n ∷ [])
    separator ← pop
    next separator more
    where
    next : String → Words → Parser Words
    next "," more = levels k more
    next ">" more = return more
    next _ _ = fail

  -- Keep the actual variables, including their order, on the wire.
  arguments : Words → Words
  arguments [] = []
  arguments (a ∷ as) = "," ∷ a ∷ arguments as

  application : Prefix → Params → Parser ℕ
  application (telescope fs ns) (params i ys _) = do
    a ← pop
    j ← given (position a fs)
    n ← given (O.at ns j)
    let xs = O.take n ys
    same-size (length xs) n
    let text = "(" ∷ i ∷ (arguments xs ++ (")" ∷ []))
    sequence text
    return j

  extend : Params → String → ℕ → Params
  extend (params i ys js) x j = params i (ys ++ (x ∷ [])) (js ++ (j ∷ []))

  rest : ℕ → Prefix → Words → Params → Parser Params
  rest zero _ _ _ = fail
  rest (suc k) fs ops p = do
    t ← pop
    more t
    where
    more : String → Parser Params
    more ")" = return p
    more "," = do
      y ← local (Params.index p ∷ (Params.names p ++ ops))
      expect ":"
      j ← application fs p
      rest k fs ops (extend p y j)
    more _ = fail

  -- Earlier operations may occur in the codomain. Keep their
  -- names disjoint from the new formal prefix.
  arrow : ℕ → Prefix → Words → Parser Params
  arrow k fs ops = do
    expect "("
    i ← local ops
    phrase ": Int"
    p ← rest k fs ops (params i [] [])
    expect "->"
    return p

  family-arity : ℕ → Prefix → Parser ℕ
  family-arity k fs = do
    simple ← ahead "Int"
    read simple
    where
    read : Bool → Parser ℕ
    read true = phrase "Int ->" >> return 0
    read false = do
      p ← arrow k fs []
      check (sequential 0 (Params.domains p))
      return (length (Params.names p))

  families : ℕ → Words → Words → Prefix → Parser Prefix
  families k _ [] fs = expect "]" >> return fs
  families k reserved (u ∷ us) fs@(telescope gs ns) = do
    g ← family (reserved ++ gs)
    expect ":"
    ar ← family-arity k fs
    phrase "Type @<"
    expect u
    expect ">"
    comma ← ahead ","
    skip comma
    families k reserved us (telescope (gs ++ (g ∷ [])) (ns ++ (ar ∷ [])))
    where
    skip : Bool → Parser ⊤
    skip true = expect ","
    skip false = same-size (length us) 0

  -- All pre-result and post-result families take their entire
  -- prefix. Only the selected result family can take a shorter one.
  full : ℕ → List ℕ → Parser ⊤
  full _ [] = return tt
  full j (n ∷ ns) = same-size j n >> full (suc j) ns

  result-at : ℕ → List ℕ → ℕ → Parser (ℕ × ℕ)
  result-at _ [] _ = fail
  result-at j (n ∷ ns) zero = do
    yes _ ← return (O.fits n j) where no _ → fail
    full (suc j) ns
    return (n , length ns)
  result-at j (n ∷ ns) (suc m) = same-size n j >> result-at (suc j) ns m

  result : ℕ → Prefix → Words → Params → Parser (ℕ × List O.Expr)
  result k (telescope gs ns) ops (params i xs _) = do
    name ← pop
    j ← given (position name gs)
    n ← given (O.at ns j)
    ts ← E.indices (E.scope i xs [] ops) k
    same-size (length ts) n
    return (j , ts)

  read-result : String → Parser ⊤ → Parser B.Mode
  read-result root payload = expect "->" >> ahead root >>= wrap
    where
    wrap : Bool → Parser B.Mode
    wrap true = expect root >> expect "[" >> payload >> expect "]" >> return B.optional
    wrap false = payload >> return B.direct

  -- k is the final callback. Its result must be exactly the target
  -- under the formal prefix.
  params-of : D.Columns → ℕ → Prefix → Params → Words → List O.Operation → Parser Head
  params-of _ zero _ _ _ _ = fail
  params-of c (suc k) fs@(telescope gs ns) p@(params _ xs _) ops hs = do
    name ← local (D.Columns.names c ++ xs ++ ops)
    expect ":"
    callback ← ahead "("
    more name callback
    where
    conclusion : ℕ → List O.Expr → Parser ⊤
    conclusion j ps = do
      i , qs ← result k fs ops p
      same-size j i
      E.agree ps qs

    finish : String → Params → ℕ → List O.Expr → Parser Head
    finish name q j ps = do
      let n = length xs
      same-size n j
      check (sequential 0 (Params.domains q))
      same-size n (length (Params.names q))
      ar , extra ← result-at 0 ns n
      mode ← read-result (D.Tags.root (D.Columns.constructors c)) (conclusion j ps)
      let s = O.telescope n ar extra hs ps
      return (header c gs xs (ops ++ (name ∷ [])) s mode)

    next : String → Params → ℕ → List O.Expr → Bool → Parser Head
    next name q j ps true = expect ")" >> finish name q j ps
    next name q j ps false =
      let js = Params.domains q
          op = O.declared-op (profile js) (length js) j ps
      in params-of c k fs p (ops ++ (name ∷ [])) (hs ++ (op ∷ []))

    more : String → Bool → Parser Head
    more name false = do
      same-size (length ops) 0
      j ← application fs p
      same-size j (length xs)
      expect ","
      params-of c k fs (extend p name j) [] []
    more name true = do
      q ← arrow k fs ops
      j , ps ← result k fs ops q
      expect ","
      end ← ahead ")"
      next name q j ps end

read : ℕ → Parser Head
read k = do
  forms ← D.preamble
  phrase "fn @<"
  us ← levels k []
  f ← local (tokens "n xs ok")
  expect "["
  fs ← families k (D.Forms.globals forms) us empty
  c ← D.leading f forms
  params-of c k fs (params "n" [] []) [] []
