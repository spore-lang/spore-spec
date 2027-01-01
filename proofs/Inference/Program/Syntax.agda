{-# OPTIONS --safe --without-K #-}

-- Resolved pure source. A name denotes a member of one recursive
-- group. A direct call retains every actual in its original position.
-- Applications to the returned value are ordinary applications.
module Inference.Program.Syntax where

open import Foundation
open import Arithmetic.Integer public using (ℤ; pos; neg)
open import Evidence.Decision public using (Choice; miss; hit; then-match)
open import Data.Matrix public using (Grade; unknown; weak; strong)

infixr 6 _⇒_
data Ty : Set where
  int bool unit : Ty
  list : Ty → Ty
  product sum _⇒_ : Ty → Ty → Ty
  -- A leaf carries a value of A. A fork supplies a child for each I.
  tree : Ty → Ty → Ty

-- A closure may be in a field. In that case first eliminate the field
-- and apply it. Scalar conversion cannot decide function equality.
Ground : Ty → Set
Ground int = ⊤
Ground bool = ⊤
Ground unit = ⊤
Ground (list a) = Ground a
Ground (product a b) = Ground a × Ground b
Ground (sum a b) = Ground a × Ground b
Ground (tree _ _) = ⊥
Ground (_ ⇒ _) = ⊥

private
  _>>=_ = then-match

type-equal : ∀ a b → Choice (_≡_ {A = Ty} a b)
type-equal int int = hit refl
type-equal bool bool = hit refl
type-equal unit unit = hit refl
type-equal (list a) (list b) = do
  refl ← type-equal a b
  hit refl
type-equal (product a b) (product c d) = do
  refl ← type-equal a c
  refl ← type-equal b d
  hit refl
type-equal (sum a b) (sum c d) = do
  refl ← type-equal a c
  refl ← type-equal b d
  hit refl
type-equal (tree a i) (tree b j) = do
  refl ← type-equal a b
  refl ← type-equal i j
  hit refl
type-equal (a ⇒ b) (c ⇒ d) = do
  refl ← type-equal a c
  refl ← type-equal b d
  hit refl
type-equal _ _ = miss

data Side : Set where
  left right : Side

data Pair : Set where
  tuple item : Pair

-- The children of a pattern are in test order. Values and coverage
-- columns stay in declaration order. A nested selection skips the
-- current field to choose one in the later-domains product.
data FieldOrder : Set where
  direct-order reverse-order : FieldOrder
  further : FieldOrder → FieldOrder

-- Counts of unconsumed fields to the left and right of a selection.
-- The last field is the right component of the final product.
column : ℕ → ℕ → FieldOrder
column zero _ = direct-order
column (suc n) (suc m) = further (column n (suc m))
column (suc zero) zero = reverse-order
column (suc (suc n)) zero = further (column (suc n) zero)

-- A written wildcard demands the field head. An omitted field has
-- identical coverage and bindings but is skipped by the head reducer.
data Pattern : Set where
  discard : Bool → Pattern
  bind empty : Pattern
  annotated : Ty → Pattern → Pattern
  number : ℤ → Pattern
  test : Bool → Pattern
  tag : Side → Pattern → Pattern
  ordered : FieldOrder → Pair → Pattern → Pattern → Pattern

pattern fields k p q = ordered direct-order k p q
pattern swapped k p q = ordered reverse-order k p q

pattern wild = discard true
pattern omitted = discard false

at : ∀ {A : Set} → ℕ → List A → Choice A
at _ [] = miss
at zero (x ∷ xs) = hit x
at (suc i) (x ∷ xs) = at i xs

module Language (Name : Set) where
  mutual
    data Term : Set where
      var : ℕ → Term
      integer : ℤ → Term
      bit : Bool → Term
      sole : Term
      nil : Ty → Term
      put : Pair → Term → Term → Term
      inject : Side → Ty → Term → Term
      grow : Ty → Ty → Side → Term → Term
      lam : Ty → Term → Term
      app : Term → Term → Term
      let-in : Term → Term → Term
      -- Taking a function as a value gives no evidence about its
      -- eventual argument. Only a direct invocation records one.
      entry : Name → Term
      invoke : Name → List Term → Term
      match : Term → Rows → Term

    data Tests : Set where
      done : Tests
      check : Pattern → Term → Tests → Tests

    data Rows : Set where
      end : Rows
      arm : Pattern → Tests → Term → Rows → Rows

  -- The explicit telescope is checked as a whole. At execution the
  -- ordinary lambda and application rules retain left-to-right order.
  apply-all : Term → List Term → Term
  apply-all t [] = t
  apply-all t (x ∷ xs) = apply-all (app t x) xs

  bind-all : List Ty → Term → Term
  bind-all [] t = t
  bind-all (a ∷ as) t = lam a (bind-all as t)

  arrows : List Ty → Ty → Ty
  arrows [] b = b
  arrows (a ∷ as) b = a ⇒ arrows as b

  -- A nullary invocation enters the definition with the empty
  -- environment. Only an actual first argument opens a curried tail.
  later-domains : List Ty → List Ty
  later-domains [] = []
  later-domains (_ ∷ as) = as

  record Definition : Set where
    constructor define
    field
      domains : List Ty
      result : Ty
      code : Term

    body = bind-all (later-domains domains) code
  open Definition public

  Program = Name → Definition

  -- No meta-language functions in a closure. Its environment is
  -- captured at introduction and is independent of the calling scope.
  data Value : Set where
    neutral : ℕ → Value
    -- A fresh integer outside a finite set of literal heads.
    other : List ℤ → ℕ → Value
    lit : ℤ → Value
    flag : Bool → Value
    one none : Value
    pack : Pair → Value → Value → Value
    wrap : Side → Value → Value
    closure : Term → List Value → Value
    global : Name → Value

  Env = List Value

-- Client scripts and strict execution consult the same interface.
-- Its domain fixes the names in scope, independently of their bodies.
module BodyMap (Name : Set) where
  open Language Name using (Term)
  Bodies = Name → Choice Term

  infix 4 _⊆_
  _⊆_ : Bodies → Bodies → Set
  δ ⊆ ε = ∀ f {t} → δ f ≡ hit t → ε f ≡ hit t

-- Replay and the closed examples must agree on the actual signature.
-- Two independently defined functions out of ⊥ need not be convertible.
closed-program : Language.Program ⊥
closed-program ()
