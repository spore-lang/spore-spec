{-# OPTIONS --safe --without-K #-}

-- Collect a typed selector together with the list of source sites.
-- The selector follows a successful run all the way to one of those
-- sites. It never guesses a row or assumes a symbolic test succeeded.
open import Foundation
open import Data.Dickson using (Fin)
open import Inference.Program.Syntax
open import Inference.Program.Flow using (Table)
open import Inference.Program.Patterns using (Context; Origin; Fits; Mask)
import Inference.Program.Patterns as Patterns
import Inference.Program.Replay as R
import Inference.Program.Operands as O
import Data.Enumeration as List

module Inference.Program.Delivery {m : ℕ} (D : Language.Program (Fin m)) (direct : Table m)
    (q : R.Query m) where

open Language (Fin m)
import Inference.Program.Returns (Fin m) as Rtn
open Rtn using (Label; Shape; emit; recur)
open Patterns.Scope {Fin m} using (origin)
open R.Review m D direct q using (Typed; module Typed)
open import Inference.Program.Machine D
open import Inference.Program.Typing D direct using (Has)
open import Inference.Program.Telescope D using (Evaluated)
open import Inference.Program.Continuation D using (resume-run)
import Inference.Program.SourcePath D as P
import Inference.Program.CallTrace D q as Trace
open import Inference.Program.Match (Fin m) using (probe; found; failed)
open import Inference.Program.Factor (Fin m) using (Prior; after; initial; respects; module Failure)
open import Inference.Program.Frames D direct q hiding (leaf; module Q)
open Entrance
open Measurement
open import Inference.Program.Agreement D using (agree; Outcome; skip; take)
open import Inference.Program.Rank D using (Envs; Axes; base; Related; Holds; mark; yield; extend; append)
import Inference.Program.Substitution D as S

private
  variable
    Γ Δ : Context
    n : Axes
    ρ ξ γ : Env
    c d′ : P.Cursor
    path : List ℕ
    i : ℕ
    sites tailSites : List Leaf
    labels more : List Label
    p : Pattern
    x t : Term
    gs : Tests
    bs : Rows
    a : Ty
    g : Origin
    d : ℕ
    mask : Mask d a
    s′ : Shape t
    ss : Rtn.Branches bs

-- Recording a site preserves its position and the exact operand. In
-- particular a body cannot silently omit a statically shadowed row.
label : Leaf → Label
label c = Leaf.path c , Leaf.action c , Leaf.argument c

root : Shape (R.Query.witness q) → Env → P.Cursor
root = P.body-at []

record Selected (n : Axes) (sites : List Leaf) (γ : Env) (cursor : P.Cursor) (v : Value) : Set where
  constructor selected
  field
    site : Leaf
    position : At site sites
    locals related : Env
    provenance : Envs n (Leaf.lexical site) locals related
    actual : Instance (Leaf.frame site) γ locals
    arrived : P.Reaches cursor (label site) locals
    returns : (run (Leaf.argument site) locals ▷ []) ↝ (return v ▷ [])

  private j = P.job-of cursor
  enters = P.enters arrived
  fits = untracked provenance

  whole : (j ▷ []) ↝ (return v ▷ [])
  whole = enters [] returns

  -- The callback can be chosen after any later substitution. Its
  -- argument is computed at this site with these particular captures.
  resume : ∀ σ f k {z} → (apply f (S.val σ v) ▷ k) ↝ z →
    ((S.task σ j ▷ arg f ∷ k) ↝ z) ×
    ((run (Leaf.argument site) (S.env σ locals) ▷ arg f ∷ k) ↝ z)
  resume σ f k h = let r = S.replay σ returns (arg f ∷ k) (move refl h)
    in follow (S.under σ (arg f ∷ k) (enters [] stop)) r , r

-- The same checked declaration may have an independent proof for a
-- second endpoint. The proof must work at every intermediate caller.
private
  module AtEndpoint (rhs : Term) = R.Review m D direct
    (R.query (R.Query.types q) (R.Query.carrier q) (R.Query.left-end q) rhs (R.Query.witness q))

Covers : Term → Set
Covers = AtEndpoint.Universal

record Invocation (plan : Shape (R.Query.witness q)) (sites : List Leaf) (v : Value) : Set where
  constructor invocation
  private module C = Trace plan
  field
    rank : Axes
    caller-env mate : Env
    admissible : Envs base (R.Query.Γ q) caller-env mate
    -- The local operand and the family it indexes can change
    -- together. Record the index map from the original call.
    operand : Value
    reindex : O.Pull
    aligns : O.project reindex v operand ≡ v
    selection : Selected rank sites caller-env (root plan caller-env) operand

  -- Identify both endpoint runs with the result of this invocation.
  -- Selection fixes the value, including when the right endpoint was
  -- established only after the inductive pass.
  runs : ∀ {rhs} → Covers rhs → AtEndpoint.RunsAt rhs caller-env operand
  runs {rhs} correct =
    let _ , paths = R.Review.Universal.all-inputs correct admissible
    in subst (AtEndpoint.RunsAt rhs caller-env)
        (unique (snd (snd paths)) (Selected.whole selection)) paths

  event = C.at-call (label (Selected.site selection)) caller-env (Selected.locals selection)

record Finished (plan : Shape (R.Query.witness q)) (sites : List Leaf) (initial : Env) (v local-index : Value) : Set where
  constructor finished
  private
    module C = Trace plan
    Step = Invocation plan sites v
  field
    previous : List Step
    last : Step
    applies : Leaf.action (Selected.site (Invocation.selection last)) ≡ emit

  -- Include the actual terminal application, even for a direct return.
  invocations = previous ++ (last ∷ [])
  calls = map Invocation.event invocations

  field
    checked : ∀ {rhs} → Covers rhs → C.Chain rhs local-index initial calls

module _ {plan : Shape (R.Query.witness q)} {cs : List Leaf}
    {a b : Env} {r : Axes} {u : Value} (e : Envs base (R.Query.Γ q) a b)
    (s : Selected r cs a (root plan a) u)
    (i : At (label (Selected.site s)) (Rtn.labels [] plan)) {v : Value}
    (a′ : O.Pull) (aligned : O.project a′ v u ≡ v) where
  private
    module C = Trace plan
    open Selected s using (site; locals; arrived; returns)
    current : Invocation plan cs v
    current = invocation r a b e u a′ aligned s

    visit-selected : ∀ {rhs} → Covers rhs → C.Visit rhs u (label site) a locals
    visit-selected correct =
      let l , h , _ = Invocation.runs current correct
      in C.visit i (resume-run l) (resume-run h) arrived (resume-run returns)

  direct-call : Leaf.action site ≡ emit → Finished plan cs a v u
  direct-call eq = finished [] current eq λ proof → C.finish (visit-selected proof) eq

  recursive-call : ∀ {ts δ c w} → Leaf.action site ≡ recur ts c →
    Evaluated locals (R.Query.types q) ts δ → O.project (O.pull c) u w ≡ u →
    Finished plan cs δ v w → Finished plan cs a v u
  recursive-call eq xs step (finished previous last h ok) =
    finished (current ∷ previous) last h λ proof →
      C.advance (visit-selected proof) eq xs step (ok proof)

-- Keep the proof of completion abstract when instantiating the
-- kernel interpretation. The selected trace is needed only at a
-- concrete caller, never to decide which written sites exist.
record Completion (plan : Shape (R.Query.witness q)) (sites : List Leaf) : Set where
  no-eta-equality
  constructor completion
  field
    finish : ∀ {ρ ξ v} → Envs base (R.Query.Γ q) ρ ξ →
      (run (R.Query.witness q) ρ ▷ []) ↝ (return v ▷ []) → Finished plan sites ρ v v

private
  join : ∀ cs ds → map label (cs ++ ds) ≡ map label cs ++ map label ds
  join [] _ = refl
  join (c ∷ cs) ds = cong (label c ∷_) (join cs ds)

record Collected (labels : List Label) (P : List Leaf → Set) : Set where
  constructor collect
  field
    entries : List Leaf
    exact : map label entries ≡ labels
    deliver : P entries

Route : Axes → List Leaf → Env → P.Cursor → Set
Route n sites γ c = ∀ {v} → (P.job-of c ▷ []) ↝ (return v ▷ []) → Selected n sites γ c v

Body : Scope Γ → List ℕ → Shape t → List Leaf → Set
Body {Γ} s path plan sites = ∀ {n γ ρ ξ} → Instance s γ ρ → Envs n Γ ρ ξ →
  Route n sites γ (P.body-at path plan ρ)

Alternatives : Scope Γ → Term → Value → Prior → Ty → Origin → List ℕ → ℕ → Rtn.Branches bs → List Leaf → Set
Alternatives {Γ} s t v h a g path i plan sites = ∀ {n γ ρ ξ x y} →
  Subject s v γ ρ x → Runs (run t ρ) x → respects h x → Envs n Γ ρ ξ → Related a x y →
  Holds g n (mark a x y) → Route n sites γ (P.rows-at (P.next path i plan x ρ))

Guards : Scope Γ → List ℕ → Tests → Shape t → List Leaf → Set
Guards {Γ} s path gs plan sites = ∀ {n γ ρ ξ} → Instance s γ ρ → Envs n Γ ρ ξ → ∀ {r tailSites} →
  ((¬ (gs ≡ done)) → Route n tailSites γ (P.rows-at r)) →
  Route n (sites ++ tailSites) γ (P.tests-at path plan r gs ρ)

-- A successful unguarded pattern cannot reach the following row.
-- A failed guard, even after many successes, retries from the caller
-- of this row, with no claim that the row's pattern failed.
later : Prior → Pattern → Tests → Prior
later h p done = after h p
later h _ (check _ _ _) = h

private
  retry-ok : ∀ gs h p {x} → respects h x → (¬ (gs ≡ done)) → respects (later h p gs) x
  retry-ok done _ _ _ no′ = abort (no′ refl)
  retry-ok (check _ _ _) _ _ e _ = e

  miss-ok : ∀ gs h → Fits d a g p Δ mask → ∀ {x y} → Related a x y →
    respects h x → probe p x ≡ failed → respects (later h p gs) x
  miss-ok done h f r = Failure.continue D h f r
  miss-ok (check _ _ _) _ _ _ e _ = e

  earlier : (∀ {l} → At l sites → At l tailSites) → P.Step c d′ →
    Route n sites γ d′ → Route n tailSites γ c
  earlier i f k h with k (suffix (P.enter f [] stop) h)
  ... | selected c p η θ e a g r = selected c (i p) η θ e a (P.via f g) r

  dispatch : ∀ (prior : List Leaf) {r b u w} → Outcome n Δ b u w →
    (∀ {xs ys} → u ≡ found xs → Envs n Δ xs ys → Route n (prior ++ sites) γ (P.tests-at path s′ r gs (xs ++ ρ))) →
    (u ≡ failed → Route n sites γ (P.rows-at r)) →
    (∀ {z} → P.decide path s′ r gs ρ u ≡ hit z → P.Step c z) → Route n (prior ++ sites) γ c
  dispatch lefts skip yes′ no′ enter = earlier (List.suffix lefts) (enter refl) (no′ refl)
  dispatch _ (take b) yes′ no′ enter = earlier id (enter refl) (yes′ refl b)

site : ∀ c → Collected (label c ∷ [])
  (Body (Leaf.frame c) (Leaf.path c) (Rtn.terminal {t = Leaf.argument c} (Leaf.action c)))
site c = collect (c ∷ []) refl λ i e p → selected c here _ _ e i P.at-site p

empty-rows : ∀ {s : Scope Γ} {v h} → Collected [] (Alternatives s x v h a g path i Rtn.end′)
empty-rows = collect [] refl λ { _ _ _ _ _ _ (move () _) }

commit : ∀ {s : Scope Γ} → Collected labels (Body s path s′) → Collected labels (Guards s path done s′)
commit (collect cs eq h) = collect cs eq λ i e r → earlier List.prefix P.commit-step (h i e)

row : ∀ {s : Scope Γ} {v h} → Fits d a g p Δ mask → (z : Entrance s x v h p Δ) →
  Collected labels (Guards (inner z) (path ++ (i ∷ [])) gs s′) →
  Collected more (Alternatives s x v (later h p gs) a g path (suc i) ss) →
  Collected (labels ++ more) (Alternatives s x v h a g path i (Rtn.row {p = p} {gs = gs} s′ ss))
row {p = p} {gs = gs} {h = h} f z (collect cs x k) (collect ds y rest′) =
  collect (cs ++ ds) (trans (join cs ds) (cong₂ _++_ x y)) λ a path b e r m →
  let back = λ ok {v} z → rest′ a path ok e r m {v} z in
  dispatch cs (agree f r m)
    (λ eq u → k (install z a path b eq) (append u e) (λ nonempty → back (retry-ok gs h p b nonempty)))
    (λ eq → back (miss-ok gs h f r b eq)) P.try-step

module Checked (typed : Typed) where
  open Typed.Total.Same typed using (tracked)

  binding : ∀ {s : Scope Γ} → Has miss Γ x a → (m : Measurement s x) →
    Collected labels (Body (bind-local {a = a} (origin Γ x) (range m) (value m)) path s′) →
    Collected labels (Body s path (Rtn.binding {x = x} s′))
  binding h m (collect cs exact k) = collect cs exact λ i e →
    let yield _ _ p _ (l , b) = tracked h e in
    earlier id (P.let-step p) (k (bind-ok (fst (realize m i e p))) (extend l b e))

  split : ∀ {s : Scope Γ} → Has miss Γ x a → (m : Measurement s x) →
    Collected labels (Alternatives (range m) x (value m) initial a (origin Γ x) path 0 ss) →
    Collected labels (Body s path (Rtn.split {x = x} ss))
  split h m (collect cs exact k) = collect cs exact λ i e →
    let yield _ _ p _ (l , b) = tracked h e in
    earlier id (P.match-step p) (k (fst (realize m i e p)) p tt e l b)

  condition : ∀ {s : Scope Γ} → Has miss Γ x a → (m : Measurement s x) →
    Fits d a (origin Γ x) p Δ mask → (z : Entrance (range m) x (value m) initial p Δ) →
    Collected labels (Guards (inner z) path gs s′) → Collected labels (Guards s path (check p x gs) s′)
  condition h m f z (collect cs exact k) = collect cs exact λ i e next →
    let yield _ _ probe-run _ (l , b) = tracked h e
        back = λ {v} z → next (λ ()) {v} z
        ok = fst (realize m i e probe-run)
    in dispatch cs (agree f l b) (λ eq u → k (install z ok probe-run tt eq) (append u e) (λ _ → back))
      (λ _ → back) (P.guard-step probe-run)
