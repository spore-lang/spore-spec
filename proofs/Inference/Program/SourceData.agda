{-# OPTIONS --safe --without-K #-}

-- Data columns and constructor names of the text reader. Only closed
-- declarations with the stated field shapes can be represented by these
-- two payloads. Retain all names until the last pattern has been read.
module Inference.Program.SourceData where

open import Foundation
open import Data.Dickson using (Fin)
open import Inference.Program.SourceTokens
open import Inference.Program.Syntax as S using (Ty; Pattern; module Language)
open Language (Fin 0) using (Term; Tests; var; app; bit; done) renaming (check to guard)
open import Evidence.Decision using (Choice; hit; miss)

record Tags : Set where
  constructor tags
  field
    root full empty field-name : String

option = tags "Option" "Some" "None" "value"

data Domain : Set where
  linear : Domain
  binary : (name leaf fork label children : String) → Domain

record Forms : Set where
  constructor forms
  field
    domain : Domain
    constructors : Tags

  globals : Words
  globals with domain
  ... | linear = Tags.root constructors ∷ []
  ... | binary t _ _ _ _ = t ∷ Tags.root constructors ∷ []

private
  -- Type parameters are checked on the declaration as well as at
  -- every use. Both case orders carry the same distinction.
  cases : String → String → Parser Tags
  cases t a = do
    x ← family []
    expect "{"
    empty ← ahead "}"
    first x empty
    where
    field-of : Parser String
    field-of = do
      phrase "pub field"
      key ← local []
      expect ":"
      expect a
      phrase "; }"
      return key

    first : String → Bool → Parser Tags
    first x true = do
      expect "}"
      y ← family (x ∷ [])
      expect "{"
      key ← field-of
      return (tags t y x key)
    first x false = do
      key ← field-of
      y ← family (x ∷ [])
      phrase "{}"
      return (tags t x y key)

  declared : Bool → Parser Forms
  declared true = do
    expect "@<"
    level ← local []
    expect ">"
    t ← family []
    expect "["
    a ← family (t ∷ [])
    phrase ": Type @<"
    expect level
    phrase "> ] { cases {"
    labels ← cases t a
    phrase "} }"
    return (forms linear labels)
  declared false = do
    t ← family []
    phrase "{ cases {"
    leaf ← family []
    phrase "{ pub field"
    label ← local []
    phrase ": Int ; }"
    fork ← family (leaf ∷ [])
    phrase "{ pub field"
    children ← local []
    phrase ": Bool ->"
    expect t
    phrase "; } } }"
    return (forms (binary t leaf fork label children) option)

preamble : Parser Forms
preamble = ahead "type" >>= begin
  where
  begin : Bool → Parser Forms
  begin true = expect "type" >> ahead "@<" >>= declared
  begin false = return (forms linear option)

-- The caller starts with a structural input, an optional Boolean
-- guard parameter and a leading integer index. Names for these columns
-- are fixed in the fragment. Pattern and payload binders are fresh.
record Columns : Set where
  constructor columns
  field
    owner : String
    forms′ : Forms
    flag : Bool

  open Forms forms′ public

  index : ℕ
  index with flag
  ... | true = 2
  ... | false = 1

  names : Words
  names with flag
  ... | true = owner ∷ "xs" ∷ "ok" ∷ "n" ∷ []
  ... | false = owner ∷ "xs" ∷ "n" ∷ []

  types : List Ty
  types = carrier domain ∷ suffix flag
    where
    carrier : Domain → Ty
    carrier linear = S.list S.int
    carrier (binary _ _ _ _ _) = S.tree S.int S.bool

    suffix : Bool → List Ty
    suffix true = S.bool ∷ S.int ∷ []
    suffix false = S.int ∷ []

leading : String → Forms → Parser Columns
leading f fs = do
  phrase "( xs :"
  carrier (Forms.domain fs)
  expect ","
  gate ← ahead "ok"
  read-flag gate
  phrase "n : Int ,"
  return (columns f fs gate)
  where
  carrier : Domain → Parser ⊤
  carrier linear = phrase "List [ Int ]"
  carrier (binary t _ _ _ _) = expect t

  read-flag : Bool → Parser ⊤
  read-flag true = phrase "ok : Bool ,"
  read-flag false = return tt

-- A head binder is also a possible new leading index. Children of
-- a binary node are obtained only by applying its branch to a bit.
data Bindings : Set where
  none : Bindings
  rest descend : String → Bindings
  pair : String → String → Bindings

bound : Bindings → Words
bound none = []
bound (rest x) = x ∷ []
bound (descend f) = f ∷ []
bound (pair x y) = x ∷ y ∷ []

width : Bindings → ℕ
width = length ∘ bound

private
  list-pattern : Words → String → Parser (Pattern × Bindings)
  list-pattern _ "Empty" = phrase "{}" >> return (S.empty , none)
  list-pattern ns "Item" = do
    expect "{"
    head ← ahead "value"
    item head
    where
    item : Bool → Parser (Pattern × Bindings)
    item false = do
      phrase "rest : let"
      x ← local ns
      phrase ", ... }"
      return (S.swapped S.item S.bind S.omitted , rest x)
    item true = do
      phrase "value : let"
      x ← local ns
      phrase ", rest : let"
      y ← local (x ∷ ns)
      expect "}"
      return (S.fields S.item S.bind S.bind , pair x y)
  list-pattern _ _ = fail

  node : Words → String → String → Bool → Parser (Pattern × Bindings)
  node ns label next false = do
    expect next
    phrase ": let"
    f ← local ns
    expect "}"
    return (S.tag S.right S.bind , descend f)
  node _ label _ true = ahead "..." >>= leaf
    where
    leaf : Bool → Parser (Pattern × Bindings)
    leaf true = phrase "... }" >> return (S.tag S.left S.omitted , none)
    leaf false = do
      expect label
      phrase ": 0 }"
      return (S.tag S.left (S.number (S.pos 0)) , none)

  head-pattern : Domain → Words → Parser (Pattern × Bindings)
  head-pattern linear ns = do
    phrase "List [ Int ] ."
    tag ← pop
    p , bs ← list-pattern ns tag
    return (S.annotated (S.list S.int) p , bs)
  head-pattern (binary name leaf fork label next) ns = do
    expect name
    expect "."
    left ← ahead leaf
    expect (which left)
    expect "{"
    node ns label next left
    where
    which : Bool → String
    which true = leaf
    which false = fork

  when : Bool → Bindings → Bool → Parser Tests
  when _ _ false = return done
  when false _ true = fail
  when true bs true = phrase "when ( ok )" >> return (guard (S.test true) (var (width bs + 1)) done)

row : Columns → Words → Parser (Pattern × Tests × Bindings)
row c ns = do
  p , bs ← head-pattern (Columns.domain c) ns
  gs ← ahead "when" >>= when (Columns.flag c) bs
  expect "=>"
  return (p , gs , bs)

private
  bit-value : String → Parser Term
  bit-value "true" = return (bit true)
  bit-value "false" = return (bit false)
  bit-value _ = fail

  child : Bindings → String → Parser Term
  child (rest x) y = check (x ≟ y) >> return (var 0)
  child (pair _ x) y = check (x ≟ y) >> return (var 1)
  child (descend f) y = do
    check (f ≟ y)
    expect "("
    v ← pop >>= bit-value
    expect ")"
    return (app (var 0) v)
  child none _ = fail

  input : Bindings → String → Parser Term
  input bs "xs" = return (var (width bs))
  input bs x = child bs x

  argument : Bindings → String → Parser Term
  argument bs "ok" = return (var (width bs + 1))
  argument _ x = bit-value x

  flags : Bool → Bindings → Parser (List Term)
  flags false _ = return []
  flags true bs = do
    v ← pop >>= argument bs
    expect ","
    return (v ∷ [])

  target : Columns → Bindings → Bool → Parser Term
  target c bs false = expect "n" >> return (var (width bs + Columns.index c))
  target _ (pair x _) true = expect x >> return (var 0)
  target _ _ true = fail

arguments : Columns → Bindings → Bool → Parser (List Term)
arguments c bs changed = do
  t ← pop >>= input bs
  expect ","
  us ← flags (Columns.flag c) bs
  n ← target c bs changed
  return (t ∷ (us ++ (n ∷ [])))
