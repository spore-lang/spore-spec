{-# OPTIONS --safe --without-K #-}

-- Read both branches of an ordered result elimination. Calls occupy
-- positions even when all their arguments are equal. The only reuse
-- allowed here is an equality of arguments in the same data scope.
open import Inference.Program.SourceTelescope using (Head)

import Inference.Program.SourceData as D

module Inference.Program.SourceBlock (h : Head) (bindings : D.Bindings) where

open import Foundation
open import Data.Dickson using (Fin)
open import Inference.Program.Syntax using (module Language)
open Language (Fin 0) using (Term)
open import Data.Decision using (position?)
open import Inference.Program.StateEquality {Fin 0} (λ ()) position? using (terms-eq)
open import Evidence.Decision using (Choice; hit; miss; nat?)
open import Inference.Program.SourceTokens
import Inference.Program.Branch as B
import Inference.Program.BranchSharing as Sharing
import Inference.Program.Operands as O
import Inference.Program.Transfers as T
import Inference.Program.SourceOperands as E
open E using (Request; call)
open Head h

Block = B.Code Term

private
  open import Inference.Program.SourceArguments h bindings

  plain : Words → ℕ → Parser O.Expr
  plain ys = E.plain (expressions ys)

  Previous = List (Request × ℕ)

  same : Request → Request → Bool
  same (call i c) (call j d) with terms-eq i j | Sharing.change c d
  ... | yes _ | hit _ = true
  ... | _ | _ = false

  earlier : Previous → Request → Choice ℕ
  earlier [] _ = miss
  earlier ((u , i) ∷ us) r with same u r
  ... | true = hit i
  ... | false = earlier us r

  record Scope : Set where
    constructor scope
    field
      values sums : Words
      requests : List Request
      direct opened : Previous

    taken = D.bound bindings ++ reserved ++ values ++ sums

  empty = scope [] [] [] [] []

  bind : Scope → String → Scope
  bind (scope ys ns rs ds os) x = scope (ys ++ (x ∷ [])) ns rs ds os

  store : Scope → String → Request → Scope
  store (scope ys ns rs ds os) x r = scope ys (ns ++ (x ∷ [])) (rs ++ (r ∷ [])) ds os

  -- A positional gap represents an inserted call. The empty name
  -- cannot be lexed as a subsequent reference to that temporary.
  gaps : Scope → List Request → Scope
  gaps γ [] = γ
  gaps γ (_ ∷ rs) = gaps (bind γ "") rs

  insert : List Request → Block → Block
  insert [] b = b
  insert (r ∷ rs) b = B.embedded (Request.data-args r) (Request.change r) (insert rs b)

  add : Scope → String → Request → Scope × B.Binding
  add γ@(scope ys ns rs ds os) x r with mode
  ... | B.optional = store γ x r , B.own O.let-bound
  ... | B.direct with earlier ds r
  ...   | hit i = bind γ x , B.repeated i
  ...   | miss = scope (ys ++ (x ∷ [])) ns rs (ds ++ ((r , length ys) ∷ [])) os , B.own O.let-bound

  record Subject : Set where
    constructor subject
    field
      index representative : ℕ
      caller : Request

  inspect : Scope → String → Parser Subject
  inspect γ x = do
    i ← given (position x (Scope.sums γ))
    r ← given (O.at (Scope.requests γ) i)
    return (subject i (origin i (earlier (Scope.opened γ) r)) r)
    where
    origin : ℕ → Choice ℕ → ℕ
    origin i miss = i
    origin _ (hit j) = j

  expose : Scope → Subject → String → Scope
  expose (scope ys ns rs ds os) (subject i _ r) x =
    scope (ys ++ (x ∷ [])) ns rs ds (os ++ ((r , i) ∷ []))

  -- Read the full specialization on every pattern. A name from the
  -- first row never enters the second row's scope.
  tag : ℕ → List O.Expr → Parser Bool
  tag k target = do
    expect (D.Tags.root labels)
    expect "["
    family-name ← given (O.at names (O.count signature))
    expect family-name
    ps ← E.indices (expressions []) k
    E.agree target ps
    phrase "] ."
    pop >>= which
    where
    which : String → Parser Bool
    which x with x ≟ D.Tags.full labels | x ≟ D.Tags.empty labels
    ... | true | false = return true
    ... | false | true = return false
    ... | _ | _ = fail

  branch : Scope → Subject → Bool → Parser Scope
  branch γ j true = do
    expect "{"
    expect (D.Tags.field-name labels)
    phrase ": let"
    x ← local (Scope.taken γ)
    phrase "} =>"
    return (expose γ j x)
  branch γ _ false = phrase "{} =>" >> return γ

  opposite : Bool → Bool → Parser ⊤
  opposite true false = return tt
  opposite false true = return tt
  opposite _ _ = fail

  split : ∀ {A : Set} → ℕ → Scope → (Scope → Parser A) →
    (Scope → Subject → Bool → A → A → Parser Block) → Parser Block
  split k γ body join = expect "match" >> ahead owner >>= read
    where
    rows : Scope → Subject → Parser Block
    rows δ j = do
      expect "{"
      let goal = T.Site.child signature (Request.change (Subject.caller j))
      p ← tag k goal
      a ← branch δ j p
      l ← body a
      expect ","
      q ← tag k goal
      opposite p q
      b ← branch δ j q
      r ← body b
      end "}"
      join δ j p l r

    read : Bool → Parser Block
    read false = pop >>= inspect γ >>= rows γ
    read true = do
      r ← request k
      let δ = store γ "" r
      b ← rows δ (enter r (length (Scope.sums γ)) (earlier (Scope.opened γ) r))
      return (B.ask (Request.data-args r) (Request.change r) b)
      where
      enter : Request → ℕ → Choice ℕ → Subject
      enter r i miss = subject i i r
      enter r i (hit j) = subject i j r

  rhs : ℕ → Scope → Parser O.Expr
  rhs k γ = plain (Scope.values γ) k

  line : ℕ → Scope → Parser (O.Expr × List Request)
  line k γ with mode
  ... | B.direct = E.Lines.line (expressions (Scope.values γ)) owner (after-name k) k
  ... | B.optional = E.Lines.line (expressions (Scope.values γ)) owner fail k

  payload : ℕ → Scope → Bool → Parser Block
  payload k γ true = do
    expect "{"
    expect (D.Tags.field-name labels)
    expect ":"
    t ← rhs k γ
    expect "}"
    return (B.give t)
  payload _ _ false = phrase "{}" >> return B.nothing

  result : ℕ → Scope → Parser Block
  result k γ with mode
  ... | B.direct = do
    t , rs ← line k γ
    return (insert rs (B.give t))
  ... | B.optional = do
    ctor ← ahead (D.Tags.root labels)
    finish ctor
    where
    deliver : String → Parser Block
    deliver x with x ≟ owner
    ... | true = do
      r ← after-name k
      return (B.embedded (Request.data-args r) (Request.change r) (B.give-sum (length (Scope.sums γ))))
    ... | false = do
      j ← given (position x (Scope.sums γ))
      return (B.give-sum j)

    finish : Bool → Parser Block
    finish true = tag k (O.result signature) >>= payload k γ
    finish false = pop >>= deliver

  -- Separate grammar productions for a let right-hand side and
  -- a final elimination. The former joins two inferred row types.
  statements : ℕ → Bool → Scope → Parser Block
  statements zero _ _ = fail
  statements (suc k) in-block γ = do
    binding ← ahead "let"
    start binding
    where
    continue : Scope → Parser Block
    continue δ = expect ";" >> statements k true δ

    ordinary : String → Bool → Parser Block
    ordinary x false = do
      t , rs ← line k γ
      b ← continue (bind (gaps γ rs) x)
      return (insert rs (B.define t b))
    ordinary x true = do
      r ← request k
      let δ , p = add γ x r
      b ← continue δ
      return (B.request p (Request.data-args r) (Request.change r) b)

    capture : String → Bool → Parser Block
    capture x false = ahead owner >>= ordinary x
    capture x true = split k γ (rhs k) λ δ j p l r → do
      b ← continue (bind δ x)
      return (B.bind-from (Subject.index j) (Subject.representative j) p l r b)

    final : Bool → Parser Block
    final false = result k γ
    final true = split k γ (statements k false) λ _ j p l r →
      return (B.inspect-from (Subject.index j) (Subject.representative j) p l r)

    body : Bool → Parser Block
    body true = do
      expect "{"
      b ← statements k true γ
      expect "}"
      return b
    body false = ahead "match" >>= final

    start : Bool → Parser Block
    start false = ahead "{" >>= body
    start true = do
      check in-block
      expect "let"
      x ← local (Scope.taken γ)
      expect "="
      ahead "match" >>= capture x

-- Base patterns have no smaller recursive input.
read : ℕ → Parser Block
read k with D.bound bindings
... | [] = base mode
  where
  base : B.Mode → Parser Block
  base B.direct = plain [] k >>= λ t → return (B.give t)
  base B.optional = tag k (O.result signature) >>= payload k empty
... | _ = statements k false empty
