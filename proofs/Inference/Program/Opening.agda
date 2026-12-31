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
open import Inference.Program.Patterns using (Context; free; truth; Fits)
open import Inference.Program.Typing D direct using
  (Has; bind′; match′; Branches; finish; plain; guarded; Conditions; body′; test′)
open R.Review m D direct q using (Typed; module Typed; typecheck)
open import Inference.Program.Rank D using (Envs; extend; base; Related; yield)
import Inference.Program.Substitution D as Sub
open import Evidence.Decision using (nat?)
open import Inference.Program.Match (Fin m) using (probe; found; module Change; module Columns)
open import Inference.Program.Refinement (Fin m) using (restore; Equation; recover)
open import Inference.Program.Machine D using (run; _▷_; complete)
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

-- A scope grows only at its head. In particular, two equally typed
-- variables cannot be exchanged, and a later refinement must act on
-- the entire caller suffix, even below a let or guard binding.
data Retains : Context → Env → Env → Set where
  caller : ∀ {ρ} → length ρ ≡ length Q.Γ → Retains Q.Γ ρ ρ
  extra : ∀ {Γ ξ ρ a x} → Retains Γ ξ ρ → Retains (a ∷ Γ) (x ∷ ξ) ρ

private
  variable
    Γ : Context
    ξ ρ : Env

  initial-length : ∀ ts i →
    length (R.locals m i ts) ≡ length (map (λ a → a , free) ts)
  initial-length [] i = refl
  initial-length (_ ∷ ts) i = cong suc (initial-length ts (suc i))

  unchanged : ∀ σ xs → length (Sub.env σ xs) ≡ length xs
  unchanged σ [] = refl
  unchanged σ (_ ∷ xs) = cong suc (unchanged σ xs)

  refine-all : ∀ σ → Retains Γ ξ ρ → Retains Γ (Sub.env σ ξ) (Sub.env σ ρ)
  refine-all σ (caller {ρ} e) = caller (trans (unchanged σ ρ) e)
  refine-all σ (extra h) = extra (refine-all σ h)

  -- Check each capture against one new slot of the typing derivation.
  -- The old telescope cannot be consumed to make up a short row.
  capture : ∀ Δ xs → Retains Γ ξ ρ → Choice (Retains (Δ ++ Γ) (xs ++ ξ) ρ)
  capture [] [] h = hit h
  capture (_ ∷ Δ) (_ ∷ xs) h = do
    tail ← capture Δ xs h
    hit (extra tail)
  capture _ _ _ = miss

  size : Retains Γ ξ ρ → length ξ ≡ length Γ
  size (caller e) = e
  size (extra h) = cong suc (size h)

-- Project any two related local assignments, with no equality of
-- programs, runs or results assumed.
project : Retains Γ ξ ρ → ∀ σ τ → Envs base Γ (Sub.env σ ξ) (Sub.env τ ξ) →
  Envs base Q.Γ (Sub.env σ ρ) (Sub.env τ ρ)
project (caller _) _ _ h = h
project (extra p) σ τ (extend _ _ h) = project p σ τ h

record Scope (Γ : Context) : Set where
  constructor scope
  field
    inputs locals : Env
    retained : Retains Γ locals inputs
    next : ℕ
    history : List Binding
open Scope

start : Scope Q.Γ
start = scope Q.ρ Q.ρ (caller (initial-length Q.types 0)) (length Q.ρ) []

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

  enter : ∀ Δ → Pattern → Value → Scope Γ → Choice (Scope (Δ ++ Γ))
  enter Δ p x (scope ρ ξ h n hs) with probe p x in e
  ... | found xs = do
    r ← capture Δ xs h
    hit (scope ρ (xs ++ ξ) r n (entered p x xs ξ e ∷ hs))
  ... | _ = miss

  refine : ∀ {d a g p Δ l} → Scope Γ → Prior → Value → Fits d a g p Δ l → Choice (Scope (Δ ++ Γ))
  refine {p = p} {Δ} (scope ρ ξ h n hs) ks v _ = do
    σ , k ← assignment ks p v n
    let module S = Change σ
    enter Δ p (S.val v) (scope (S.env ρ) (S.env ξ) (refine-all σ h) k (map (change σ) hs))

  failed : Prior → Pattern → Prior
  failed (except ks) (number i) = except (i ∷ ks)
  failed _ (test false) = forced true
  failed _ (test true) = forced false
  failed ks _ = ks

record Leaf : Set where
  constructor leaf
  field
    path : List ℕ
    context : Context
    frame : Scope context
    argument : Term
    typing : Has miss context argument Q.carrier

  aligned : length (locals frame) ≡ length context
  aligned = size (retained frame)

  caller-related = project (retained frame)

-- Enumerate leaves by written arm index, even when an earlier row
-- covers a later one. An unresolved guard or failed assumption cannot
-- remove an obligation: the entire construction then fails.
module Collect (fuel : ℕ) where
  private
    value : Scope Γ → Term → Choice Value
    value s t = then-match (evaluate fuel (run t (locals s) ▷ [])) λ v → hit (fst v)

  -- Follow the witness derivation itself. A guarded continuation gets
  -- the context extended by its tests; its sibling gets the original
  -- context. No type or binder list is supplied by the recorder.
  mutual
    sites : ∀ {Γ t} → List ℕ → Scope Γ → Has miss Γ t Q.carrier → Choice (List Leaf)
    sites path s (bind′ {x = x} _ h) = do
      v ← value s x
      sites path (scope (inputs s) (v ∷ locals s) (extra (retained s)) (next s) (history s)) h
    sites path s (match′ {x = x} _ bs _) = do
      v ← value s x
      rows path s v initial 0 bs
    sites {Γ} {t} path s h = hit (leaf path Γ s t h ∷ [])

    rows : ∀ {Γ a g d bs ms} → List ℕ → Scope Γ → Value → Prior → ℕ →
      Branches miss Γ a g Q.carrier d bs ms → Choice (List Leaf)
    rows path s v ks i finish = hit []
    rows path s v ks i (plain {p = p} f h rest) = do
      t ← refine s ks v f
      hs ← sites (path ++ (i ∷ [])) t h
      ts ← rows path s v (failed ks p) (suc i) rest
      hit (hs ++ ts)
    rows path s v ks i (guarded f h rest) = do
      t ← refine s ks v f
      hs ← guards (path ++ (i ∷ [])) t h
      ts ← rows path s v ks (suc i) rest
      hit (hs ++ ts)

    guards : ∀ {Γ gs t} → List ℕ → Scope Γ → Conditions miss Γ gs t Q.carrier → Choice (List Leaf)
    guards path s (body′ h) = sites path s h
    -- A literal Boolean guard binds nothing. Even a false guard
    -- leaves its body subject to static checking.
    guards path s (test′ {x = bit _} {p = test _} _ truth gs) = guards path s gs
    guards path s (test′ {x = x} _ f gs) = do
      v ← value s x
      t ← refine s initial v f
      guards path t gs

open import Evidence.Decision using (Witness; extract)
open import Inference.Program.Execution D using
  (End; stop-at; module Goal; module Stopped)
open import Data.Decision using (All; accepts; position?)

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

    observation : Dec Left → Dec Right → Observation
    observation x y = map fst context , accepts x , accepts y

    passed-report : Claim → Observation
    passed-report (p , q) = observation (yes p) (yes q)

    record Failure : Set where
      constructor refused
      field
        x : Dec Left
        y : Dec Right
        refute : ¬ Claim
      report = observation x y

    private
      compare : End lhs → End rhs → End arg → Claim ⊎ Failure
      compare a b z with Stopped.decide a z position? | Stopped.decide b z position?
      ... | yes p | yes q = inl (p , q)
      ... | no h | v = inr (refused (no h) v λ e → h (fst e))
      ... | yes p | no h = inr (refused (yes p) (no h) λ e → h (snd e))

    judge : ℕ → Choice (Claim ⊎ Failure)
    judge n = do
      z ← stop-at n arg
      x ← stop-at n lhs
      y ← stop-at n rhs
      hit (compare x y z)

  -- A refusal certifies the entire checked prefix, including the
  -- first bad arm. No comparison is required on the unvisited suffix.
  data Prefix : List Leaf → Set where
    error-at : ∀ {c cs} → AtLeaf.Failure c → Prefix (c ∷ cs)
    passed : ∀ {c cs} → AtLeaf.Claim c → Prefix cs → Prefix (c ∷ cs)

  failed-path : ∀ {xs} → Prefix xs → List ℕ
  failed-path (error-at {c} _) = Leaf.path c
  failed-path (passed _ rest) = failed-path rest

  failed-report : ∀ {xs} → Prefix xs → List Observation
  failed-report (error-at e) = AtLeaf.Failure.report e ∷ []
  failed-report (passed {c} p rest) = AtLeaf.passed-report c p ∷ failed-report rest

  refute : ∀ {xs} → Prefix xs → ¬ All AtLeaf.Claim xs
  refute (error-at e) all = AtLeaf.Failure.refute e (all here)
  refute (passed _ rest) all = refute rest (λ i → all (there i))

  private
    scan : ℕ → ∀ xs → Choice (All AtLeaf.Claim xs ⊎ Prefix xs)
    scan n [] = hit (inl λ ())
    scan n (c ∷ cs) with AtLeaf.judge c n
    ... | miss = miss
    ... | hit (inr e) = hit (inr (error-at e))
    ... | hit (inl p) with scan n cs
    ...   | miss = miss
    ...   | hit (inr ps) = hit (inr (passed p ps))
    ...   | hit (inl ps) = hit (inl λ { here → p ; (there i) → ps i })

    observe : ∀ xs → All AtLeaf.Claim xs → List Observation
    observe [] _ = []
    observe (c ∷ cs) h = AtLeaf.passed-report c (h here) ∷ observe cs (λ p → h (there p))

  source : ℕ → Choice (Typed × List Leaf)
  source n = do
    typed ← typecheck
    cs ← Collect.sites n [] start (Typed.witness-ok typed)
    hit (typed , cs)

  module Sites (n : ℕ) (p : Witness (source n)) where
    typed = fst (extract (source n) p)
    leaves = snd (extract (source n) p)
    paths = map Leaf.path leaves
    Converted = All AtLeaf.Claim leaves

    private
      check-all : Choice Converted
      check-all = do
        inl p ← scan n leaves
          where (inr _) → miss
        hit p

      check-prefix : Choice (Prefix leaves)
      check-prefix = do
        inr e ← scan n leaves
          where (inl _) → miss
        hit e

    verify : Witness check-all → Converted
    verify = extract check-all

    reject : Witness check-prefix → Prefix leaves
    reject = extract check-prefix

    report : Converted → List Observation
    report = observe leaves

    later : Converted → ∀ {c} → At c leaves → ∀ σ k → AtLeaf.Instantiated c σ k
    later proof {c} e = AtLeaf.commutes c (proof e)

    -- A substitution may unblock a shared test. Related environments
    -- provide the two witness runs by the very same fundamental theorem.
    -- Conversion supplies both endpoints on each side, six runs in all.
    related : Converted → ∀ {c} → At c leaves → ∀ σ τ →
      Envs base (Leaf.context c) (Sub.env σ (locals (Leaf.frame c))) (Sub.env τ (locals (Leaf.frame c))) →
      Σ Value λ v → Σ Value λ w → AtLeaf.After c σ v × AtLeaf.After c τ w × Related Q.carrier v w
    related proof {c} i σ τ e with Typed.Total.evaluate typed (Leaf.typing c) e
    ... | yield v w p q h = v , w , AtLeaf.finish c (proof i) σ (complete p) ,
      AtLeaf.finish c (proof i) τ (complete q) , h

    -- Only an actual suspended comparison at the reported site can
    -- refute the collection. A failed search has no such consequence.
    stuck : ∀ {c} → At c leaves → Witness (AtLeaf.obstructed c position? n) → ¬ Converted
    stuck {c} e h all = extract (AtLeaf.obstructed c position? n) h (all e)
