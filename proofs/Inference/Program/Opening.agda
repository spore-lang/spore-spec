{-# OPTIONS --safe --without-K #-}

-- Refine the caller and lexical locals together. A constructor pattern
-- supplies its shape; every capture and every unmentioned projection
-- gets a distinct fresh slot. No later tests are guessed by this pass.
open import Foundation
open import Data.Dickson using (Fin)
open import Inference.Program.Syntax
open import Inference.Program.Flow using (Table)
import Inference.Program.Replay as R

module Inference.Program.Opening {m : ℕ} (D : Language.Program (Fin m))
    (direct : Table m) (q : R.Query m) where

module Q = R.Query q
open Language (Fin m)
open import Inference.Program.Patterns using (Context)
open import Inference.Program.Typing D direct using
  (Has; bind′; match′; Branches; finish; plain; guarded; Conditions; body′; test′)
open R.Review m D direct q using (Typed; module Typed; typecheck)
open import Inference.Program.Rank D using (Envs; base; Related)
import Inference.Program.Substitution D as Sub
open import Evidence.Decision using (nat?)
open import Inference.Program.Match (Fin m) using (probe; found; module Change; module Columns)
open import Inference.Program.Refinement (Fin m) using (restore; Equation; recover)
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

  -- Failure of an unguarded Boolean test fixes the remaining bit.
  -- Failure of an integer test only excludes that literal.
  data Prior : Set where
    except : List ℤ → Prior
    forced : Bool → Prior

  initial = except []

  exclude : Prior → ℕ → Value
  exclude (except []) i = neutral i
  exclude (except ks) i = other ks i
  exclude (forced b) _ = flag b

  shape : Prior → Pattern → ℕ → ℕ → Choice (Value × ℕ)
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

  -- Only an unconstrained slot can acquire an arbitrary shape. For a
  -- tuple guard such as (enabled, Item { … } = tail), use the existing
  -- components. Substitute the first refinement into the second, so
  -- aliasing cannot turn a repeated slot into two independent inputs.
  -- The test on the *entire* original subject is required below.
  assignment : Prior → Pattern → Value → ℕ → Choice ((ℕ → Value) × ℕ)
  assignment ks (annotated _ p) v n = assignment ks p v n
  assignment ks p (neutral i) n = do
    x , k ← shape ks p i n
    hit (replace i x , k)
  assignment _ (tag _ p) (wrap _ v) n = assignment initial p v n
  assignment _ (ordered o _ p q) (pack _ x y) n = do
    a , b , _ ← Columns.pick o x y
    σ , k ← assignment initial p a n
    τ , l ← assignment initial q (Change.val σ b) k
    hit (Change.val τ ∘ σ , l)
  assignment _ _ _ n = hit (neutral , n)

  enter : Pattern → Value → Scope → Choice Scope
  enter p x (scope ρ ξ n hs) with probe p x in e
  ... | found xs = hit (scope ρ (xs ++ ξ) n (entered p x xs ξ e ∷ hs))
  ... | _ = miss

  refine : Scope → Prior → Value → Pattern → Choice Scope
  refine (scope ρ ξ n hs) ks v p = do
    σ , k ← assignment ks p v n
    let module S = Change σ
    enter p (S.val v) (scope (S.env ρ) (S.env ξ) k (map (change σ) hs))

  failed : Prior → Pattern → Prior
  failed (except ks) (number i) = except (i ∷ ks)
  failed _ (test false) = forced true
  failed _ (test true) = forced false
  failed ks _ = ks

record Leaf : Set where
  constructor leaf
  field
    path : List ℕ
    frame : Scope
    argument : Term
    context : Context
    typing : Has miss context argument Q.carrier
    aligned : length (locals frame) ≡ length context

-- Enumerate leaves by written arm index, even when an earlier row
-- covers a later one. An unresolved guard or failed assumption cannot
-- remove an obligation: the entire construction then fails.
module Collect (fuel : ℕ) where
  private
    value : Scope → Term → Choice Value
    value s t = then-match (evaluate fuel (run t (locals s) ▷ [])) λ v → hit (fst v)

    terminal : ∀ {Γ t} → List ℕ → Scope → Has miss Γ t Q.carrier → Choice (List Leaf)
    terminal {Γ} {t} path s h with nat? (length (locals s)) (length Γ)
    ... | yes e = hit (leaf path s t Γ h e ∷ [])
    ... | no _ = miss

  -- Follow the witness derivation itself. A guarded continuation gets
  -- the context extended by its tests; its sibling gets the original
  -- context. No type or binder list is supplied by the recorder.
  mutual
    sites : ∀ {Γ t} → List ℕ → Scope → Has miss Γ t Q.carrier → Choice (List Leaf)
    sites path s (bind′ {x = x} _ h) = do
      v ← value s x
      sites path (scope (inputs s) (v ∷ locals s) (next s) (history s)) h
    sites path s (match′ {x = x} _ bs _) = do
      v ← value s x
      rows path s v initial 0 bs
    sites path s h = terminal path s h

    rows : ∀ {Γ a g d bs ms} → List ℕ → Scope → Value → Prior → ℕ →
      Branches miss Γ a g Q.carrier d bs ms → Choice (List Leaf)
    rows path s v ks i finish = hit []
    rows path s v ks i (plain {p = p} _ h rest) = do
      t ← refine s ks v p
      hs ← sites (path ++ (i ∷ [])) t h
      ts ← rows path s v (failed ks p) (suc i) rest
      hit (hs ++ ts)
    rows path s v ks i (guarded {p = p} _ h rest) = do
      t ← refine s ks v p
      hs ← guards (path ++ (i ∷ [])) t h
      ts ← rows path s v ks (suc i) rest
      hit (hs ++ ts)

    guards : ∀ {Γ gs t} → List ℕ → Scope → Conditions miss Γ gs t Q.carrier → Choice (List Leaf)
    guards path s (body′ h) = sites path s h
    -- A literal Boolean guard binds nothing. Even a false guard
    -- leaves its body subject to static checking.
    guards path s (test′ {x = bit _} {p = test _} _ _ gs) = guards path s gs
    guards path s (test′ {x = x} {p = p} _ _ gs) = do
      v ← value s x
      t ← refine s initial v p
      guards path t gs

open import Evidence.Decision using (Witness; extract)
open import Inference.Program.Execution D using
  (Run; execute; module Goal; Against; same-data; apart-data; comparison-result; against; compare)
open import Data.Decision using (All; accepts)

-- The endpoints share the refined caller. The argument of refl is
-- evaluated in the larger scope, with pattern captures and let slots.
module Review where
  Observation = List Ty × Bool × Bool

  module AtLeaf (c : Leaf) where
    open Leaf c
    lhs = run Q.left-end (inputs frame) ▷ []
    rhs = run Q.right-end (inputs frame) ▷ []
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
      report = map fst context , accepts (compare a z) , accepts (compare b z)

    record Failure : Set where
      constructor refused
      field
        x : Against lhs arg
        y : Against rhs arg
        refute : ¬ Claim
      report = map fst context , comparison-result x , comparison-result y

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

  failed-report : ∀ {xs} → Prefix xs → List Observation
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

    observe : ∀ xs → All AtLeaf.Proof xs → List Observation
    observe [] _ = []
    observe (c ∷ cs) h = AtLeaf.Proof.report (h here) ∷ observe cs (λ p → h (there p))

  source : ℕ → Choice (Typed × List Leaf)
  source n = do
    typed ← typecheck
    cs ← Collect.sites n [] (start Q.ρ) (Typed.witness-ok typed)
    hit (typed , cs)

  module Sites (n : ℕ) (p : Witness (source n)) where
    typed = fst (extract (source n) p)
    leaves = snd (extract (source n) p)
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

    report : Proof → List Observation
    report = observe leaves

    converted : Proof → Converted
    converted proof {c} e = AtLeaf.Proof.conversions (proof e)

    later : Proof → ∀ {c} → At c leaves → ∀ σ → Σ Value (AtLeaf.After c σ)
    later proof {c} e = AtLeaf.Proof.commutes (proof e)

    -- The local runs enjoy the same higher-order relation as the
    -- whole witness whenever the two later environments are related.
    related : ∀ {c} → At c leaves → ∀ σ τ {v w} →
      Envs base (Leaf.context c) (Sub.env σ (locals (Leaf.frame c))) (Sub.env τ (locals (Leaf.frame c))) →
      AtLeaf.After c σ v → AtLeaf.After c τ w → Related Q.carrier v w
    related {c} _ σ τ e (_ , _ , p) (_ , _ , r) = Total.results (Leaf.typing c) e p r
      where module Total = Typed.Total typed

    -- Only an actual suspended comparison at the reported site can
    -- refute the collection. A failed search has no such consequence.
    stuck : ∀ {c} → At c leaves → Witness (AtLeaf.obstructed c n) → ¬ Converted
    stuck {c} e h all = extract (AtLeaf.obstructed c n) h (all e)
