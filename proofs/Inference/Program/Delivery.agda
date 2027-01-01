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
import Data.Enumeration as List

module Inference.Program.Delivery {m : ℕ} (D : Language.Program (Fin m)) (direct : Table m)
    (q : R.Query m) where

open Language (Fin m)
open import Inference.Program.Returns (Fin m) using (Label; emit)
open Patterns.Scope {Fin m} using (origin)
open R.Review m D direct q using (Typed; module Typed)
open import Inference.Program.Machine D
open import Inference.Program.Typing D direct using (Has)
open import Inference.Program.Telescope D using (Prefix)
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
    j l : Job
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

record Selected (n : Axes) (sites : List Leaf) (γ : Env) (j : Job) (v : Value) : Set where
  constructor selected
  field
    site : Leaf
    position : At site sites
    locals related : Env
    provenance : Envs n (Leaf.lexical site) locals related
    actual : Instance (Leaf.frame site) γ locals
    enters : Prefix j (run (Leaf.argument site) locals)
    returns : (run (Leaf.argument site) locals ▷ []) ↝ (return v ▷ [])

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

-- A completed dependent computation reaches an actual k or refl.
-- After one or more tail calls the final caller can be different.
record Finished (sites : List Leaf) (v : Value) : Set where
  constructor finished
  field
    rank : Axes
    caller-env : Env
    final : Selected rank sites caller-env (run (R.Query.witness q) caller-env) v
    applies : Leaf.action (Selected.site final) ≡ emit

-- Keep the proof of completion abstract when instantiating the
-- kernel interpretation. The selected trace is needed only at a
-- concrete caller, never to decide which written sites exist.
record Completion (sites : List Leaf) : Set where
  no-eta-equality
  constructor completion
  field
    finish : ∀ {ρ ξ v} → Envs base (R.Query.Γ q) ρ ξ →
      (run (R.Query.witness q) ρ ▷ []) ↝ (return v ▷ []) → Finished sites v

-- Recording a site preserves its position and the exact operand. In
-- particular a body cannot silently omit a statically shadowed row.
label : Leaf → Label
label c = Leaf.path c , Leaf.action c , Leaf.argument c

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

Route : Axes → List Leaf → Env → Job → Set
Route n sites γ j = ∀ {v} → (j ▷ []) ↝ (return v ▷ []) → Selected n sites γ j v

Body : Scope Γ → Term → List Leaf → Set
Body {Γ} s t sites = ∀ {n γ ρ ξ} → Instance s γ ρ → Envs n Γ ρ ξ → Route n sites γ (run t ρ)

Alternatives : Scope Γ → Term → Value → Prior → Ty → Origin → Rows → List Leaf → Set
Alternatives {Γ} s t v h a g bs sites = ∀ {n γ ρ ξ x y} →
  Subject s v γ ρ x → Runs (run t ρ) x → respects h x → Envs n Γ ρ ξ → ∀ i → Related a x y →
  Holds g n (mark a x y) → Route n sites γ (select (retry x ρ i bs))

Guards : Scope Γ → Tests → Term → List Leaf → Set
Guards {Γ} s gs t sites = ∀ {n γ ρ ξ} → Instance s γ ρ → Envs n Γ ρ ξ → ∀ {r tailSites} →
  ((¬ (gs ≡ done)) → Route n tailSites γ (select r)) → Route n (sites ++ tailSites) γ (guards r gs t ρ)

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

  earlier : (∀ {c} → At c sites → At c tailSites) → Prefix j l → Route n sites γ l → Route n tailSites γ j
  earlier i f k h with k (suffix (f [] stop) h)
  ... | selected c p η θ e a g r = selected c (i p) η θ e a (λ s z → f s (g s z)) r

  dispatch : ∀ {r b u w} → Outcome n Δ b u w →
    (∀ {xs ys} → u ≡ found xs → Envs n Δ xs ys → Route n sites γ (guards r gs t (xs ++ ρ))) →
    (u ≡ failed → Route n sites γ (select r)) →
    (∀ k {z} → branch r gs t ρ k u ≡ hit z → (j ▷ k) ↝ z) → Route n sites γ j
  dispatch skip yes′ no′ enter = earlier id (λ k → follow (enter k refl)) (no′ refl)
  dispatch (take b) yes′ no′ enter = earlier id (λ k → follow (enter k refl)) (yes′ refl b)

site : ∀ c → Collected (label c ∷ []) (Body (Leaf.frame c) (Leaf.argument c))
site c = collect (c ∷ []) refl λ i e p → selected c here _ _ e i (λ _ r → r) p

empty-rows : ∀ {s : Scope Γ} {v h} → Collected [] (Alternatives s x v h a g end)
empty-rows = collect [] refl λ { _ _ _ _ _ _ _ (move () _) }

commit : ∀ {s : Scope Γ} → Collected labels (Body s t) → Collected labels (Guards s done t)
commit (collect cs eq h) = collect cs eq λ i e r → earlier List.prefix (λ _ → move refl) (h i e)

row : ∀ {s : Scope Γ} {v h} → Fits d a g p Δ mask → (z : Entrance s x v h p Δ) →
  Collected labels (Guards (inner z) gs t) →
  Collected more (Alternatives s x v (later h p gs) a g bs) →
  Collected (labels ++ more) (Alternatives s x v h a g (arm p gs t bs))
row {p = p} {gs = gs} {h = h} f z (collect cs x k) (collect ds y rest′) =
  collect (cs ++ ds) (trans (join cs ds) (cong₂ _++_ x y)) λ a path b e i r m →
  let back = λ ok {v} z → rest′ a path ok e (suc i) r m {v} z in
  dispatch (agree f r m) (λ eq u → k (install z a path b eq) (append u e) (λ nonempty → back (retry-ok gs h p b nonempty)))
    (λ eq → earlier (List.suffix cs) (λ _ z → z) (back (miss-ok gs h f r b eq))) (λ _ q → move q stop)

module Checked (typed : Typed) where
  open Typed.Total.Same typed using (tracked)

  binding : ∀ {s : Scope Γ} → Has miss Γ x a → (m : Measurement s x) →
    Collected labels (Body (bind-local {a = a} (origin Γ x) (range m) (value m)) t) → Collected labels (Body s (let-in x t))
  binding h m (collect cs exact k) = collect cs exact λ i e →
    let yield _ _ p _ (l , b) = tracked h e in
    earlier id (λ _ z → move refl (p _ (move refl z))) (k (bind-ok (fst (realize m i e p))) (extend l b e))

  split : ∀ {s : Scope Γ} → Has miss Γ x a → (m : Measurement s x) →
    Collected labels (Alternatives (range m) x (value m) initial a (origin Γ x) bs) → Collected labels (Body s (match x bs))
  split h m (collect cs exact k) = collect cs exact λ i e →
    let yield _ _ p _ (l , b) = tracked h e in
    earlier id (λ _ z → move refl (p _ (move refl z))) (k (fst (realize m i e p)) p tt e 0 l b)

  condition : ∀ {s : Scope Γ} → Has miss Γ x a → (m : Measurement s x) →
    Fits d a (origin Γ x) p Δ mask → (z : Entrance (range m) x (value m) initial p Δ) →
    Collected labels (Guards (inner z) gs t) → Collected labels (Guards s (check p x gs) t)
  condition h m f z (collect cs exact k) = collect cs exact λ i e next →
    let yield _ _ path _ (l , b) = tracked h e
        back = λ {v} z → next (λ ()) {v} z
        ok = fst (realize m i e path)
    in dispatch (agree f l b) (λ eq u → k (install z ok path tt eq) (append u e) (λ _ → back))
      (λ _ → earlier (List.suffix cs) (λ _ z → z) back)
      (λ _ q → move refl (path _ (move q stop)))
