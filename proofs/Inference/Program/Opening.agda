{-# OPTIONS --safe --without-K #-}

-- Refine the caller and lexical locals together. A constructor pattern
-- supplies its shape; every capture and every unmentioned projection
-- gets a distinct fresh slot. No later tests are guessed by this pass.
open import Inference.Program.Syntax
module Inference.Program.Opening {Name : Set} (D : Language.Program Name) where

open import Foundation
open Language Name
open import Evidence.Decision using (nat?)
open import Inference.Program.Match Name using (probe; found; module Change)
open import Inference.Program.Refinement Name using (restore; Equation; recover)
open import Inference.Program.Machine D using (run; _▷_)
open import Inference.Program.Execution D using (evaluate)

private
  _>>=_ = then-match

-- Keep the successful test, including the outer suffix. This gives
-- both the bindings and the inverse equation at every later assignment.
record Binding : Set where
  constructor entered
  field
    pat : Pattern
    subject : Value
    prefix outer : Env
    success : probe pat subject ≡ found prefix

  rebuild = recover pat subject success
  later = λ σ → Equation.enter rebuild σ outer success

private
  change : (ℕ → Value) → Binding → Binding
  change σ b = entered pat (S.val subject) (S.env prefix) (S.env outer) (fst (later σ))
    where
    open Binding b
    module S = Change σ

record Scope : Set where
  constructor scope
  field
    inputs locals : Env
    next : ℕ
    history : List Binding
open Scope

start : Env → Scope
start ρ = scope ρ ρ (length ρ) []

private
  -- Count the two separate telescopes consumed by restore.
  counts : Pattern → ℕ × ℕ
  counts bind = 1 , 0
  counts (discard _) = 0 , 1
  counts (tag _ p) = counts p
  counts (annotated _ p) = counts p
  counts (ordered _ _ p q) with counts p | counts q
  ... | a , b | c , d = (a + c) , (b + d)
  counts _ = 0 , 0

  fresh : ℕ → ℕ → Env
  fresh i zero = []
  fresh i (suc n) = neutral i ∷ fresh (suc i) n

  exclude : List ℤ → ℕ → Value
  exclude [] i = neutral i
  exclude ks i = other ks i

  -- Only an unconstrained subject can acquire an arbitrary shape.
  -- On an already assembled value, require the original test to
  -- succeed. This preserves aliases introduced by a destructuring let.
  shape : List ℤ → Pattern → ℕ → ℕ → Choice (Value × ℕ)
  shape ks (discard _) i n = hit (exclude ks i , n)
  shape ks bind i n = hit (exclude ks i , n)
  shape _ p _ n = do
    let a , b = counts p
    x , [] , [] ← restore p (fresh n a) (fresh (n + a) b)
      where _ → miss
    hit (x , n + a + b)

  replace : ℕ → Value → ℕ → Value
  replace i x j with nat? i j
  ... | yes _ = x
  ... | no _ = neutral j

  assignment : List ℤ → Pattern → Value → ℕ → Choice ((ℕ → Value) × ℕ)
  assignment ks p (neutral i) n = do
    x , k ← shape ks p i n
    hit (replace i x , k)
  assignment _ _ _ n = hit (neutral , n)

  enter : Pattern → Value → Scope → Choice Scope
  enter p x (scope ρ ξ n hs) with probe p x in e
  ... | found xs = hit (scope ρ (xs ++ ξ) n (entered p x xs ξ e ∷ hs))
  ... | _ = miss

  refine : Scope → List ℤ → Value → Pattern → Choice Scope
  refine (scope ρ ξ n hs) ks v p = do
    σ , k ← assignment ks p v n
    let module S = Change σ
    enter p (S.val v) (scope (S.env ρ) (S.env ξ) k (map (change σ) hs))

  failed : List ℤ → Pattern → Tests → List ℤ
  failed ks (number i) done = i ∷ ks
  failed ks _ _ = ks

record Leaf : Set where
  constructor leaf
  field
    path : List ℕ
    frame : Scope
    argument : Term

-- Enumerate leaves by written arm index, even when an earlier row
-- covers a later one. An unresolved guard or failed assumption cannot
-- remove an obligation: the entire construction then fails.
module Collect (fuel : ℕ) where
  private
    value : Scope → Term → Choice Value
    value s t = then-match (evaluate fuel (run t (locals s) ▷ [])) λ v → hit (fst v)

    guards : Scope → Tests → Choice Scope
    guards s done = hit s
    -- A literal Boolean guard binds nothing. Even a false guard
    -- leaves its body subject to static checking.
    guards s (check (test _) (bit _) gs) = guards s gs
    guards s (check p x gs) = do
      v ← value s x
      t ← refine s [] v p
      guards t gs

  mutual
    sites : List ℕ → Scope → Term → Choice (List Leaf)
    sites path s (let-in x t) = do
      v ← value s x
      sites path (scope (inputs s) (v ∷ locals s) (next s) (history s)) t
    sites path s (match x bs) = do
      v ← value s x
      rows path s v [] 0 bs
    sites path s t = hit (leaf path s t ∷ [])

    rows : List ℕ → Scope → Value → List ℤ → ℕ → Rows → Choice (List Leaf)
    rows path s v ks i end = hit []
    rows path s v ks i (arm p gs b bs) = do
      t ← refine s ks v p
      u ← guards t gs
      hs ← sites (path ++ (i ∷ [])) u b
      ts ← rows path s v (failed ks p gs) (suc i) bs
      hit (hs ++ ts)

open import Evidence.Decision using (Witness; extract)
open import Inference.Program.Execution D using
  (Run; execute; module Goal; Against; same-data; apart-data; comparison-result; against; compare)
open import Data.Decision using (All; accepts)

-- The endpoints share the refined caller. The argument of refl is
-- evaluated in the larger scope, with pattern captures and let slots.
module Review (ρ : Env) (l r w : Term) where
  module AtLeaf (c : Leaf) where
    open Leaf c
    lhs = run l (inputs frame) ▷ []
    rhs = run r (inputs frame) ▷ []
    arg = run argument (locals frame) ▷ []
    open Goal lhs rhs arg public

    record Proof : Set where
      constructor proved
      field
        a : Run lhs
        b : Run rhs
        z : Run arg
        conversions : Claim

      commutes = later a b z conversions
      report = accepts (compare a z) , accepts (compare b z)

    record Failure : Set where
      constructor refused
      field
        x : Against lhs arg
        y : Against rhs arg
        refute : ¬ Claim
      report = comparison-result x , comparison-result y

    private
      combine : Run arg → Against lhs arg → Against rhs arg → Proof ⊎ Failure
      combine z (same-data a p) (same-data b q) = inl (proved a b z (p , q))
      combine z x@(apart-data h) y = inr (refused x y λ p → h (fst p))
      combine z x y@(apart-data h) = inr (refused x y λ p → h (snd p))

    judge : ℕ → Choice (Proof ⊎ Failure)
    judge n = do
      z ← execute n arg
      x ← against n lhs z
      y ← against n rhs z
      hit (combine z x y)

  -- A refusal certifies the entire checked prefix, including the
  -- first bad arm. No comparison is required on the unvisited suffix.
  data Prefix : List Leaf → Set where
    error-at : ∀ {c cs} → AtLeaf.Failure c → Prefix (c ∷ cs)
    passed : ∀ {c cs} → AtLeaf.Proof c → Prefix cs → Prefix (c ∷ cs)

  failed-path : ∀ {xs} → Prefix xs → List ℕ
  failed-path (error-at {c} _) = Leaf.path c
  failed-path (passed _ rest) = failed-path rest

  failed-report : ∀ {xs} → Prefix xs → List (Bool × Bool)
  failed-report (error-at e) = AtLeaf.Failure.report e ∷ []
  failed-report (passed p rest) = AtLeaf.Proof.report p ∷ failed-report rest

  refute : ∀ {xs} → Prefix xs → ¬ All AtLeaf.Claim xs
  refute (error-at e) all = AtLeaf.Failure.refute e (all here)
  refute (passed _ rest) all = refute rest (λ i → all (there i))

  private
    scan : ℕ → ∀ xs → Choice (All AtLeaf.Proof xs ⊎ Prefix xs)
    scan n [] = hit (inl λ ())
    scan n (c ∷ cs) with AtLeaf.judge c n
    ... | miss = miss
    ... | hit (inr e) = hit (inr (error-at e))
    ... | hit (inl p) with scan n cs
    ...   | miss = miss
    ...   | hit (inr ps) = hit (inr (passed p ps))
    ...   | hit (inl ps) = hit (inl λ { here → p ; (there i) → ps i })

    observe : ∀ xs → All AtLeaf.Proof xs → List (Bool × Bool)
    observe [] _ = []
    observe (c ∷ cs) h = AtLeaf.Proof.report (h here) ∷ observe cs (λ p → h (there p))

  source : ℕ → Choice (List Leaf)
  source n = Collect.sites n [] (start ρ) w

  module Sites (n : ℕ) (p : Witness (source n)) where
    leaves = extract (source n) p
    paths = map Leaf.path leaves
    Converted = All AtLeaf.Claim leaves
    Proof = All AtLeaf.Proof leaves

    private
      check-all : Choice Proof
      check-all = do
        inl p ← scan n leaves
          where (inr _) → miss
        hit p

      check-prefix : Choice (Prefix leaves)
      check-prefix = do
        inr e ← scan n leaves
          where (inl _) → miss
        hit e

    verify : Witness check-all → Proof
    verify = extract check-all

    reject : Witness check-prefix → Prefix leaves
    reject = extract check-prefix

    report : Proof → List (Bool × Bool)
    report = observe leaves

    converted : Proof → Converted
    converted proof {c} e = AtLeaf.Proof.conversions (proof e)

    later : Proof → ∀ {c} → At c leaves → ∀ σ → Σ Value (AtLeaf.After c σ)
    later proof {c} e = AtLeaf.Proof.commutes (proof e)

    -- Only an actual suspended comparison at the reported site can
    -- refute the collection. A failed search has no such consequence.
    stuck : ∀ {c} → At c leaves → Witness (AtLeaf.obstructed c n) → ¬ Converted
    stuck {c} e h all = extract (AtLeaf.obstructed c n) h (all e)
