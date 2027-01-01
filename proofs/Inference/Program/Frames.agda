{-# OPTIONS --safe --without-K #-}

-- Refine the caller and lexical locals together. A constructor pattern
-- supplies its shape; every capture and every unmentioned projection
-- gets a distinct fresh slot. No later tests are guessed by this pass.
open import Foundation
open import Data.Dickson using (Fin)
open import Inference.Program.Syntax
open import Inference.Program.Flow using (Table)
import Inference.Program.Replay as R

module Inference.Program.Frames {m : ℕ} (D : Language.Program (Fin m))
    (direct : Table m) (q : R.Query m) where

module Q = R.Query q
open Language (Fin m)
open import Inference.Program.Patterns using (Context; free; input-at; Fits)
open import Inference.Program.Returns (Fin m) using (Action)
open import Inference.Program.Typing D direct using (Has; tuple′; Arguments; none′; arg′)
open import Inference.Program.Telescope D using (Evaluated; given; done′)
open R.Review m D direct q using (Typed; module Typed)
open import Inference.Program.Rank D using (Envs; extend; nil′; base; yield; sizes; Axes)
import Inference.Program.Substitution D as Sub
import Inference.Program.Facts D as Facts
import Inference.Program.Factor (Fin m) as Factor
import Inference.Program.Match (Fin m) as Match
open import Inference.Program.Match (Fin m) using (probe; found; blocked; failed; module Change; module Rename)
open import Inference.Program.Refinement (Fin m) public using (Binding; entered)
open import Inference.Program.Factor (Fin m) using (Patch; module Patch; patch; under; narrow; refine; respects; Prior)
open import Inference.Program.Machine D using (run; Runs; unique; complete; move; stop)
open import Inference.Program.Transparency D using (Access)
open import Inference.Program.Constructor D using (variables; prefix; supplied)
open import Data.Decision using (prepend)
import Inference.Program.Forwarding D as F
import Inference.Program.Preservation D direct F.identity F.unchanged as P

private
  _>>=_ = then-match

-- Number the original inputs before entering any row. Projecting a
-- field, testing a guard or introducing a let must preserve its origin.
-- At a local conversion, we can also forget all termination claims.
numbered : (ℕ → ℕ) → List Ty → Context
numbered next [] = []
numbered next (a ∷ as) = (a , input-at (next zero)) ∷ numbered (next ∘ suc) as

erase : Context → Context
erase = map (λ p → fst p , free)

untracked : ∀ {Γ n ρ ξ} → Envs n Γ ρ ξ → Envs base (erase Γ) ρ ξ
untracked nil′ = nil′
untracked (extend r _ h) = extend r tt (untracked h)

private
  erased : ∀ i ts → erase (numbered i ts) ≡ map (λ a → a , free) ts
  erased i [] = refl
  erased i (_ ∷ ts) = cong (_ ∷_) (erased (i ∘ suc) ts)

  indexing : ∀ ts i → P.Same (map (λ a → a , free) ts) (numbered i ts)
  indexing [] _ = P.initial
  indexing (_ ∷ ts) i = P.slot (indexing ts (i ∘ suc))

  forgetting : ∀ Γ → P.Same Γ (erase Γ)
  forgetting [] = P.initial
  forgetting (_ ∷ Γ) = P.slot (forgetting Γ)

  retype : ∀ {Γ Δ t} → P.Same Γ Δ → Has miss Γ t Q.carrier → Has miss Δ t Q.carrier
  retype {Δ = Δ} {t} p h = subst (λ u → Has miss Δ u Q.carrier) (F.identical t) (P.relabel p h)

  track : ∀ i ts {ρ ξ} {n : Axes} → Envs base (map (λ a → a , free) ts) ρ ξ →
    (∀ j → n (i j) ≡ sizes ts ρ ξ j) → Envs n (numbered i ts) ρ ξ
  track i [] nil′ e = nil′
  track i (_ ∷ ts) (extend r _ h) e =
    extend r (e zero) (track (i ∘ suc) ts h (λ j → e (suc j)))

number-witness : Typed → Has miss (numbered id Q.types) Q.witness Q.carrier
number-witness t = retype (indexing Q.types id) (Typed.witness-ok t)

number-inputs : ∀ {ρ ξ} → Envs base Q.Γ ρ ξ → Envs (sizes Q.types ρ ξ) (numbered id Q.types) ρ ξ
number-inputs e = track id Q.types e (λ _ → refl)

-- A scope grows only at its head. In particular, two equally typed
-- variables cannot be exchanged, and a later refinement must act on
-- the entire caller suffix, even below a let or guard binding.
data Retains : Context → Env → Env → Set where
  caller : ∀ {ρ} → length ρ ≡ length Q.Γ → Retains (numbered id Q.types) ρ ρ
  extra : ∀ {Γ ξ ρ a x} → Retains Γ ξ ρ → Retains (a ∷ Γ) (x ∷ ξ) ρ

private
  variable
    Γ : Context
    ξ ρ : Env

  initial-length : ∀ ts i →
    length (R.locals m i ts) ≡ length (map (λ a → a , free) ts)
  initial-length [] i = refl
  initial-length (_ ∷ ts) i = cong suc (initial-length ts (suc i))

  unchanged : ∀ σ xs → length (Patch.env σ xs) ≡ length xs
  unchanged σ [] = refl
  unchanged σ (_ ∷ xs) = cong suc (unchanged σ xs)

  refine-all : ∀ σ → Retains Γ ξ ρ → Retains Γ (Patch.env σ ξ) (Patch.env σ ρ)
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

  size : Retains Γ ξ ρ → length ξ ≡ length (erase Γ)
  size (caller e) = trans e (cong length (sym (erased id Q.types)))
  size (extra h) = cong suc (size h)

-- Project any two related local assignments, with no equality of
-- programs, runs or results assumed.
project : Retains Γ ξ ρ → ∀ σ τ → Envs base (erase Γ) (Sub.env σ ξ) (Sub.env τ ξ) →
  Envs base Q.Γ (Sub.env σ ρ) (Sub.env τ ρ)
project (caller _) _ _ h = subst (λ Δ → Envs base Δ _ _) (erased id Q.types) h
project (extra p) σ τ (extend _ _ h) = project p σ τ h

-- The right environment of a concrete execution need not arrive
-- with a second symbolic assignment. Drop the same lexical prefix.
outer-env : Retains Γ ξ ρ → ∀ σ {η} → Envs base (erase Γ) (Sub.env σ ξ) η →
  Σ Env λ θ → Envs base Q.Γ (Sub.env σ ρ) θ
outer-env (caller _) _ h = _ , subst (λ Δ → Envs base Δ _ _) (erased id Q.types) h
outer-env (extra p) σ (extend _ _ h) = outer-env p σ h

record Scope (Γ : Context) : Set where
  constructor scope
  field
    inputs locals : Env
    retained : Retains Γ locals inputs
    history : List Binding
    facts : List Facts.Fact
open Scope

start : Scope (numbered id Q.types)
start = scope Q.ρ Q.ρ (caller (initial-length Q.types 0)) [] []

change : Patch → Scope Γ → Scope Γ
change f (scope γ ρ h hs fs) =
  scope (Patch.env f γ) (Patch.env f ρ) (refine-all f h)
    (map (Patch.update f) hs) (map (Facts.reindex f) fs)

-- A single assignment must realize all three components. It is the
-- original caller, the actual lexical environment and the results
-- of the earlier tests that determine the local conversion problem.
record Instance (s : Scope Γ) (γ ρ : Env) : Set where
  constructor real
  field
    slots : Facts.Assignment
    valid : Facts.Valid slots (facts s)
    caller-ok : Sub.env slots (inputs s) ≡ γ
    locals-ok : Sub.env slots (locals s) ≡ ρ
open Instance

private
  variable
    s : Scope Γ
    γ η : Env
    x y v : Value
    t : Term
    a : Ty

adapt : ∀ f (i : Instance s γ ρ) τ → Patch.Factors f (slots i) τ → Instance (change f s) γ ρ
adapt {s = scope χ ξ h hs fs} f (real σ ok e u) τ k = real τ (Facts.transport f {fs} k ok)
  (trans (Patch.Under.environment f k χ) e) (trans (Patch.Under.environment f k ξ) u)

private
  initial-slots : ∀ ts i → R.locals m i ts ≡ variables i (length (map (λ a → a , free) ts))
  initial-slots [] i = refl
  initial-slots (_ ∷ ts) i = cong (_ ∷_) (initial-slots ts (suc i))

  count : Envs base Γ ρ ξ → length ρ ≡ length Γ
  count nil′ = refl
  count (extend _ _ h) = cong suc (count h)

begin : Envs base Q.Γ ρ ξ → Instance start ρ ρ
begin {ρ = ρ} h = real (prefix ρ neutral) (λ ()) e e
  where
  e : Sub.env (prefix ρ neutral) Q.ρ ≡ ρ
  e rewrite initial-slots Q.types 0 | sym (count h) = supplied ρ neutral

record Subject (s : Scope Γ) (v : Value) (γ ρ : Env) (x : Value) : Set where
  constructor observed
  field
    scope-ok : Instance s γ ρ
    computed : Sub.val (slots scope-ok) v ≡ x

record Measurement (s : Scope Γ) (t : Term) : Set where
  constructor measure
  field
    range : Scope Γ
    value : Value
    old : ℕ → ℕ
    realize : ∀ {γ ρ ξ x n} (i : Instance s γ ρ) → Envs n Γ ρ ξ → Runs (run t ρ) x →
      Σ (Subject range value γ ρ x) λ j → ∀ k → slots (Subject.scope-ok j) (old k) ≡ slots i k
open Measurement

private
  remember : ∀ (s : Scope Γ) a t → Measurement s t
  remember {Γ} s a t = measure newer (neutral 0) suc proof
    where
    shifted = change under s
    newer = record shifted { facts = Facts.equate a t (locals shifted) (neutral 0) ∷ facts shifted }

    proof : ∀ {γ ρ ξ x n} (i : Instance s γ ρ) → Envs n Γ ρ ξ → Runs (run t ρ) x →
      Σ (Subject newer (neutral 0) γ ρ x) λ j → ∀ k → slots (Subject.scope-ok j) (suc k) ≡ slots i k
    proof {x = x} i e p =
      let z = adapt under i (prefix (x ∷ []) (slots i)) ((λ _ → refl) , (λ _ → refl))
      in observed (real (slots z) (prepend (subst (λ η → Runs (run t η) x) (sym (locals-ok z)) p) (valid z))
           (caller-ok z) (locals-ok z)) refl , (λ _ → refl)

  resolved : ∀ {s : Scope Γ} {a : Ty} {t} → Facts.Resolution (facts s) (run t (locals s)) → Measurement s t
  resolved {s = s} {a} {t} Facts.pending = remember s a t
  resolved {s = s} {t = t} (Facts.decided v h) = measure s v id λ i e p →
    observed i (sym (h (slots i) (valid i) (subst (λ η → Runs (run t η) _) (sym (locals-ok i)) p))) ,
    (λ _ → refl)

  -- A tuple guard evaluates both subjects before installing any
  -- binders. New slots from the right must also act on the left.
  together : ∀ {s : Scope Γ} {u b} → Typed → Has miss Γ t a → Has miss Γ u b → (l : Measurement s t) →
    Measurement (range l) u → Measurement s (put tuple t u)
  together {Γ = Γ} {t = t} {s = s} {u} typed h k l r =
    measure (range r) (pack tuple (Change.val (neutral ∘ old r) (value l)) (value r)) (old r ∘ old l) proof
    where
    proof : ∀ {γ ρ ξ x n} (i : Instance s γ ρ) → Envs n Γ ρ ξ → Runs (run (put tuple t u) ρ) x →
      Σ (Subject (range r) (pack tuple (Change.val (neutral ∘ old r) (value l)) (value r)) γ ρ x)
        λ j → ∀ n → slots (Subject.scope-ok j) (old r (old l n)) ≡ slots i n
    proof i e p with Typed.Total.evaluate typed h e | Typed.Total.evaluate typed k e
    ... | yield _ _ a _ _ | yield _ _ b _ _ with
      unique (complete p) (move refl (a _ (move refl (b _ (move refl stop)))))
    ...   | refl with realize l i e a
    ...     | observed j l′ , f with realize r j e b
    ...       | observed z r′ , g = observed z (cong₂ (pack tuple)
        (trans (Rename.value (old r) (slots z) (slots j) g (value l)) l′) r′) ,
        (λ n → trans (g (old l n)) (f n))

-- An argument is allowed to suspend. Each use of a later fresh slot
-- acts on the already measured arguments, just as in a tuple guard.
record ArgumentsAt (s : Scope Γ) (ts : List Term) (as : List Ty) : Set where
  constructor measured
  field
    final : Scope Γ
    vector : Env
    older : ℕ → ℕ
    instantiate : ∀ {n γ ρ ξ xs} (i : Instance s γ ρ) → Envs n Γ ρ ξ → Evaluated ρ as ts xs →
      Σ (Instance final γ ρ) λ j → (Sub.env (slots j) vector ≡ xs) ×
      (∀ k → slots j (older k) ≡ slots i k)
open ArgumentsAt

private
  add-argument : ∀ {a ts as} (l : Measurement s t) (r : ArgumentsAt (range l) ts as) →
    ArgumentsAt s (t ∷ ts) (a ∷ as)
  add-argument {Γ} {s = s} {t = t} {a} {ts} {as} l r =
    measured (final r) (Change.val (neutral ∘ older r) (value l) ∷ vector r) (older r ∘ old l) proof
    where
    proof : ∀ {n γ ρ ξ xs} (i : Instance s γ ρ) → Envs n Γ ρ ξ →
      Evaluated ρ (a ∷ as) (t ∷ ts) xs → Σ (Instance (final r) γ ρ) λ j →
      (Sub.env (slots j) (Change.val (neutral ∘ older r) (value l) ∷ vector r) ≡ xs) ×
      (∀ k → slots j (older r (old l k)) ≡ slots i k)
    proof i e (given p q) with realize l i e p
    ... | observed j eq , f with instantiate r j e q
    ...   | z , u , g = z , cong₂ _∷_
      (trans (Rename.value (older r) (slots z) (slots j) g (value l)) eq) u ,
      (λ k → trans (g (old l k)) (f k))

module Measure (boundary : Access) (fuel : ℕ) (typed : Typed) where
  read : ∀ (s : Scope Γ) → Has miss Γ t a → Choice (Measurement s t)
  read s (tuple′ x y) = do
    l ← read s x
    r ← read (range l) y
    hit (together typed x y l r)
  read {t = t} {a = a} s _ = then-match (Facts.resolve boundary (facts s) fuel (run t (locals s)))
    (hit ∘ resolved {s = s} {a} {t})

  arguments : ∀ {ts as} (s : Scope Γ) → Arguments miss Γ ts as → Choice (ArgumentsAt s ts as)
  arguments s none′ = hit (measured s [] id λ { i _ done′ → i , refl , (λ _ → refl) })
  arguments s (arg′ h t) = do
    l ← read s h
    r ← arguments (range l) t
    hit (add-argument l r)

-- Only the successful path obtains captures. This is also used for a
-- pattern following an arbitrary number of earlier tests in a guard.
record Entrance (s : Scope Γ) (t : Term) (v : Value) (h : Prior) (p : Pattern) (Δ : Context) : Set where
  constructor opens
  field
    inner : Scope (Δ ++ Γ)
    install : ∀ {γ ρ x xs} → Subject s v γ ρ x → Runs (run t ρ) x → respects h x → probe p x ≡ found xs →
      Instance inner γ (xs ++ ρ)
open Entrance

private
  variable
    Δ : Context
    p : Pattern
    h : Prior
    xs : Env

  extend-locals : ∀ {s : Scope Γ} {xs} (r : Retains (Δ ++ Γ) (xs ++ locals s) (inputs s)) hs →
    (i : Instance s γ ρ) →
    Instance (scope (inputs s) (xs ++ locals s) r hs (facts s)) γ (Sub.env (slots i) xs ++ ρ)
  extend-locals {s = s} {xs} r hs (real σ a b c) = real σ a b
    (trans (Change.append σ xs (locals s)) (cong (Sub.env σ xs ++_) c))

  holds : ∀ {v x xs} {f : Patch} (i : Instance s γ ρ) τ → Patch.Factors f (slots i) τ →
    Sub.val (slots i) v ≡ x → probe p x ≡ found xs →
    Change.Stable τ (probe p (Patch.val f v)) (found xs)
  holds {p = p} {v = v} {f = f} i τ e eq ok =
    subst (Change.Stable τ (probe p (Patch.val f v)))
      (trans (cong (probe p) (trans (Patch.Under.value f e v) eq)) ok)
      (Change.stable τ p (Patch.val f v))

  -- Record the assumption in the subject's scope, before the new
  -- captures. Only a real selection can supply its proof.
  assuming : (s : Scope Γ) → Term → Prior → Pattern → Scope Γ
  assuming s t h p = record s { facts = Facts.Premise.add (Facts.assumption h p) t (locals s) (facts s) }

  introduce : ∀ {s : Scope Γ} (t : Term) h p → Instance s γ ρ →
    Runs (run t ρ) x → respects h x → probe p x ≡ found xs → Instance (assuming s t h p) γ ρ
  introduce {s = s} t h p (real σ valid′ i l) r a e = real σ
    (Facts.Premise.justify (Facts.assumption h p) {t = t} {locals s}
      valid′ (subst (λ ξ → Runs (run t ξ) _) (sym l) r) a e) i l

  enter : ∀ {s : Scope Γ} {t} {v h p Δ} (a : Factor.Refinement h p v) →
    let f = Factor.Refinement.edit a in
    (u : Match.Result) → probe p (Patch.val f v) ≡ u → Choice (Entrance s t v h p Δ)
  enter {Γ} {s} {t} {v} {h} {p} {Δ} (refine f back) (found ys) ok = do
    let hs = entered p (Patch.val f v) ys (locals z) ok ∷ history z
    r ← capture Δ ys (retained z)
    hit (opens (scope (inputs z) (ys ++ locals z) r hs (facts z)) (ready r hs))
    where
    z = assuming (change f s) t h p
    ready : ∀ (r : Retains (Δ ++ Γ) (ys ++ locals z) (inputs z)) hs →
      ∀ {γ ρ x xs} → Subject s v γ ρ x → Runs (run t ρ) x → respects h x → probe p x ≡ found xs →
      Instance (scope (inputs z) (ys ++ locals z) r hs (facts z)) γ (xs ++ ρ)
    ready r hs (observed i refl) r′ permit success with back (slots i) permit (_ , success)
    ... | τ , e with subst (λ u → Change.Stable τ u (found _)) ok
          (holds {p = p} {v = v} {f = f} i τ e refl success)
    ...   | refl = extend-locals {s = z} {ys} r hs (introduce {s = change f s} t h p (adapt f i τ e) r′ permit success)

  enter _ blocked _ = miss
  -- The body of a statically false test must still check. Give it
  -- arbitrary fresh captures. Its literal assumption is checked
  -- locally, but no execution can enter this continuation.
  enter {s = s} {t} {v} {h} {p} {Δ} (refine f back) failed ok = do
    let z = assuming (change (patch (neutral ∘ (length Δ +_)) (length Δ +_)) (change f s)) t h p
        ys = variables 0 (length Δ)
    r ← capture Δ ys (retained z)
    hit (opens (scope (inputs z) (ys ++ locals z) r (history z) (facts z)) impossible)
    where
    impossible : ∀ {γ ρ x xs} {P : Set} → Subject s v γ ρ x → Runs (run t ρ) x → respects h x → probe p x ≡ found xs → P
    impossible (observed i refl) r′ permit success with back (slots i) permit (_ , success)
    ... | τ , e with subst (λ u → Change.Stable τ u (found _)) ok
          (holds {p = p} {v = v} {f = f} i τ e refl success)
    ...   | ()

  prepare : ∀ (s : Scope Γ) t v h p Δ (a : Factor.Refinement h p v) → Choice (Entrance s t v h p Δ)
  prepare s t v h p Δ a = enter a _ refl

open-test : ∀ (s : Scope Γ) t v h p Δ → Choice (Entrance s t v h p Δ)
open-test s t v h p Δ = then-match (narrow h p v) (prepare s t v h p Δ)

bind-local : ∀ {a} g (s : Scope Γ) v → Scope ((a , g) ∷ Γ)
bind-local g s v = scope (inputs s) (v ∷ locals s) (extra (retained s)) (history s) (facts s)

bind-ok : ∀ {a g} → Subject s v γ ρ x → Instance (bind-local {a = a} g s v) γ (x ∷ ρ)
bind-ok (observed (real σ e i l) refl) = real σ e i (cong (_ ∷_) l)

record Leaf : Set where
  constructor leaf
  field
    path : List ℕ
    action : Action
    lexical : Context
    frame : Scope lexical
    argument : Term
    tracked-typing : Has miss lexical argument Q.carrier
    allowance : ℕ

  context = erase lexical
  typing = retype (forgetting lexical) tracked-typing
  aligned : length (locals frame) ≡ length context
  aligned = size (retained frame)

  caller-related = project (retained frame)
