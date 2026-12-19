{-# OPTIONS --safe --without-K #-}

module Inference.Grouping where

open import Foundation

data Assoc : Set where left right non : Assoc

record Infix : Set where
  constructor binary
  field
    rank : ℕ
    assoc : Assoc

open Infix public

data Order : Set where low equal high : Order

compare : ℕ → ℕ → Order
compare zero zero = equal
compare zero (suc _) = low
compare (suc _) zero = high
compare (suc x) (suc y) = compare x y

data Result (A : Set) : Set where
  ok : A → Result A
  conflict : Result A

-- The chain checker remembers the last infix at each still-open rank.
-- A lower infix or an explicit parenthesis starts a fresh region.
advance : List Infix → Infix → Result (List Infix)
advance [] op = ok (op ∷ [])
advance (p ∷ ps) op with compare (rank p) (rank op)
... | low  = ok (op ∷ p ∷ ps)
... | high = advance ps op
... | equal with assoc p | assoc op
...   | left | left = ok (p ∷ ps)
...   | right | right = ok (p ∷ ps)
...   | _ | _ = conflict

-- Prefix ranks are not mixed into advance. A weak prefix can delay
-- reduction of an earlier infix but cannot make two infixes compatible.
module Chain (Token Atom : Set) where
  record Fixities : Set where
    constructor fixities
    field
      pre : Token → ℕ
      inf : Token → Infix

  open Fixities public

  data Expr : Set where
    atom : Atom → Expr
    prefix : Token → Expr → Expr
    infix-op : Expr → Token → Expr → Expr

  data Frame : Set where
    unary : Token → Frame
    pending : Expr → Token → Frame

  apply : Frame → Expr → Expr
  apply (unary t) x = prefix t x
  apply (pending a t) x = infix-op a t x

  close : List Frame → Expr → Expr
  close [] x = x
  close (f ∷ stack) x = close stack (apply f x)

  bind-before : Fixities → Frame → Token → Bool
  bind-before table (unary p) op with compare (pre table p) (rank (inf table op))
  ... | low = false
  ... | _ = true
  bind-before table (pending x p) op with compare (rank (inf table p)) (rank (inf table op))
  ... | low = false
  ... | high = true
  ... | equal with assoc (inf table op)
  ...   | right = false
  ...   | _ = true

  shift : Fixities → List Frame → Expr → Token → List Frame
  shift table [] x op = pending x op ∷ []
  shift table (f ∷ fs) x op with bind-before table f op
  ... | true = shift table fs (apply f x) op
  ... | false = pending x op ∷ f ∷ fs

  -- Parenthesized subexpressions are atoms of the enclosing chain.
  data Input : Set where
    before : Token → Input → Input
    more : Expr → Token → Input → Input
    last : Expr → Input

  group : Fixities → List Infix → List Frame → Input → Result Expr
  group ops ranks stack (last x) = ok (close stack x)
  group ops ranks stack (before p tail) = group ops ranks (unary p ∷ stack) tail
  group ops ranks stack (more x t tail) with advance ranks (inf ops t)
  ... | conflict = conflict
  ... | ok rest = group ops rest (shift ops stack x t) tail

  record Registration (Target : Set) : Set where
    constructor register
    field
      shape : Fixities
      at-site : Token → Target

  open Registration public

  parse : ∀ {T} → Registration T → Input → Result Expr
  parse reg = group (shape reg) [] []

  independent : ∀ {T U} (a : Registration T) (b : Registration U) →
                shape a ≡ shape b → (xs : Input) → parse a xs ≡ parse b xs
  independent a b eq xs = cong (λ table → group table [] [] xs) eq

  substitute : ∀ {T U} → (T → U) → Registration T → Registration U
  substitute f table = register (shape table) (f ∘ at-site table)

  definition-site : ∀ {T U} (f : T → U) (table : Registration T) (p : Token) →
                    at-site (substitute f table) p ≡ f (at-site table p)
  definition-site f table p = refl

module Examples where
  open Chain Bool ℕ

  ops : Fixities
  ops = fixities (λ _ → 1) λ where
    true → binary 5 left
    false → binary 5 right

  weak-conflict : group ops [] []
    (more (atom 0) true (before false (more (atom 1) false (last (atom 2))))) ≡ conflict
  weak-conflict = refl

  right-association : group ops [] []
    (more (atom 0) false (more (atom 1) false (last (atom 2)))) ≡
    ok (infix-op (atom 0) false (infix-op (atom 1) false (atom 2)))
  right-association = refl

  weak-prefix : group ops [] [] (before true (more (atom 1) true (last (atom 2)))) ≡
                ok (prefix true (infix-op (atom 1) true (atom 2)))
  weak-prefix = refl
