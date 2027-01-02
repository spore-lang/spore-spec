{-# OPTIONS --safe --without-K #-}

-- A return block starts in the lexical context of one selected data
-- row. Recursive inputs use that context, so no sibling can acquire a
-- size-change edge from an earlier result. The payload language can
-- freely combine returned values and local definitions.
module Inference.Program.Branch where

open import Foundation
open import Evidence.Decision using (Choice; hit; miss)
import Inference.Program.Operands as O

data Mode : Set where
  direct optional : Mode

data Failure : Set where
  conversion : O.Position → Failure
  escaping : Failure

-- A direct call binds a payload. An optional call binds an unopened
-- sum. Only the Some row of a later match introduces its payload.
-- Rows are in source order. The flag says which one is Some.
-- At a named direct let, conversion may identify the response with
-- an earlier call. For sums that conversion is applied only when a
-- payload is opened. The source subject remains in the instruction.
data Binding : Set where
  own : O.Placement → Binding
  repeated : ℕ → Binding

style : Binding → O.Placement
style (own p) = p
style (repeated _) = O.let-bound

data Code (T : Set) : Set where
  give : O.Expr → Code T
  give-sum : ℕ → Code T
  nothing : Code T
  define : O.Expr → Code T → Code T
  request : Binding → List T → O.Change → Code T → Code T
  inspect-from : ℕ → ℕ → Bool → Code T → Code T → Code T
  bind-from : ℕ → ℕ → Bool → O.Expr → O.Expr → Code T → Code T

pattern ask ts c b = request (own O.let-bound) ts c b
pattern embedded ts c b = request (own O.inserted) ts c b

pattern repeat-at i ts c b = request (repeated i) ts c b
inspect : ∀ {T} → ℕ → Bool → Code T → Code T → Code T
inspect j = inspect-from j j

bind-match : ∀ {T} → ℕ → Bool → O.Expr → O.Expr → Code T → Code T
bind-match j = bind-from j j

private
  variable
    T : Set
    b l r : Code T
    ts us : List T
    c d : O.Change
    place : Binding
    e x y : O.Expr
    j k : ℕ
    p : Bool

-- Membership by occurrence, including two identical applications.
-- Choosing a side of a match never drops a static typing obligation.
data Site {T : Set} (ts : List T) (c : O.Change) : Code T → Set where
  this : Site ts c (request place ts c b)
  next : Site ts c b → Site ts c (request place us d b)
  after : Site ts c b → Site ts c (define e b)
  joined : Site ts c b → Site ts c (bind-from j k p x y b)
  first : Site ts c l → Site ts c (inspect-from j k p l r)
  second : Site ts c r → Site ts c (inspect-from j k p l r)

-- An address records the syntactic occurrence, not the callee or its
-- arguments. The same descent at two source positions stays distinct.
location : Site ts c b → List ℕ
location this = []
location (next i) = 0 ∷ location i
location (after i) = 0 ∷ location i
location (joined i) = 2 ∷ location i
location (first i) = 0 ∷ location i
location (second i) = 1 ∷ location i

private
  drop : List ℕ → List ℕ
  drop [] = []
  drop (_ ∷ ys) = ys

-- Injectivity includes the occurrence itself, even for calls with
-- definitionally identical arguments and substitutions.
data Same {T : Set} {b : Code T} {ts c} (i : Site ts c b) : ∀ {us d} → Site us d b → Set where
  self : Same i i

identifies : (i : Site ts c b) (j : Site us d b) → location i ≡ location j → Same i j
identifies this this _ = self
identifies this (next _) ()
identifies (next _) this ()
identifies (next i) (next j) p with identifies i j (cong drop p)
... | self = self
identifies (joined i) (joined j) p with identifies i j (cong drop p)
... | self = self
identifies (after i) (after j) p with identifies i j (cong drop p)
... | self = self
identifies (first i) (first j) p with identifies i j (cong drop p)
... | self = self
identifies (second i) (second j) p with identifies i j (cong drop p)
... | self = self
identifies (first _) (second _) ()
identifies (second _) (first _) ()

-- Check the transfer of *every* static call. The evaluator later
-- takes only the calls in the selected rows.
Every : (List T → O.Change → Set) → Code T → Set
Every P b = ∀ {ts c} → Site ts c b → P ts c

verify : ∀ {P : List T → O.Change → Set} →
  (∀ ts c → Choice (P ts c)) → ∀ b → Choice (Every P b)
verify f (give _) = hit λ ()
verify f nothing = hit λ ()
verify f (give-sum _) = hit λ ()
verify f (bind-from _ _ _ _ _ b) with verify f b
... | miss = miss
... | hit h = hit λ { (joined i) → h i }
verify f (define _ b) with verify f b
... | miss = miss
... | hit h = hit λ { (after i) → h i }
verify f (request _ ts c b) with f ts c | verify f b
... | hit g | hit h = hit λ { this → g ; (next i) → h i }
... | _ | _ = miss
verify f (inspect-from _ _ _ l r) with verify f l | verify f r
... | hit g | hit h = hit λ { (first i) → g i ; (second i) → h i }
... | _ | _ = miss

-- Locate one static obligation together with its address. This is
-- also used for a row that no closed evaluation sample ever took.
module Search {A : Set} (root : Code A) (P : List A → O.Change → Set) where
  Found = Σ (List A) λ ts → Σ O.Change λ c → Site ts c root × P ts c

  private
    _or_ : Choice Found → Choice Found → Choice Found
    hit i or _ = hit i
    miss or q = q

  find : (∀ ts c → Choice (P ts c)) → ∀ b →
    (∀ {ts c} → Site ts c b → Site ts c root) → Choice Found
  find _ (give _) _ = miss
  find _ (give-sum _) _ = miss
  find _ nothing _ = miss
  find f (define _ t) p = find f t (λ i → p (after i))
  find f (bind-from _ _ _ _ _ t) p = find f t (λ i → p (joined i))
  find f (inspect-from _ _ _ l r) p =
    find f l (λ i → p (first i)) or find f r (λ i → p (second i))
  find f (request _ ts c t) p with f ts c
  ... | hit h = hit (ts , c , p this , h)
  ... | miss = find f t (λ i → p (next i))
