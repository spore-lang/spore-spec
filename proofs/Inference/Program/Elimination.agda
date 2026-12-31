{-# OPTIONS --safe --without-K #-}

-- In a dependent elimination the body may be a field, or apply an
-- open callback. Do not run a placeholder function on sample inputs.
-- Recover the actual operands and prove how any future call continues.
open import Inference.Program.Syntax

module Inference.Program.Elimination {Name : Set} (D : Language.Program Name) where

open import Foundation
open Language Name hiding (body)
open import Inference.Program.Machine D hiding (subject)
open import Inference.Program.Telescope D using (supply)
open import Inference.Program.Execution D using (evaluate)
open import Inference.Program.Conversion D using (module Def; via; within)
open import Evidence.Decision using (Witness; extract)
import Inference.Program.Substitution D as S
import Inference.Program.Match Name as P
open import Inference.Program.Refinement Name using (Binding; entered)
import Inference.Unfolding as U

private
  variable
    f v x y : Value
    ρ ξ xs : Env
    t a : Term
    ts : List Term
    s u : State

  _>>=_ = then-match

-- One group of arguments, in source order. Each application can
-- produce a closure which is the callee for the remaining arguments.
data Applies : Value → Env → Value → Set where
  ready : Applies v [] v
  more : Runs (apply f x) y → Applies y xs v → Applies f (x ∷ xs) v

apply-more : ∀ {vs} → Applies f xs y → Applies y vs v → Applies f (xs ++ vs) v
apply-more ready q = q
apply-more (more x p) q = more x (apply-more p q)

actual-arguments : ∀ {f g xs ys z} → f ≡ g → xs ≡ ys → Applies g ys z → Applies f xs z
actual-arguments refl refl a = a

private
  Returns : Env → Term → Value → Set
  Returns ρ t x = (run t ρ ▷ []) ↝ (return x ▷ [])

  data Actuals (ρ : Env) : List Term → Env → Set where
    empty′ : Actuals ρ [] []
    given : Returns ρ t x → Actuals ρ ts xs → Actuals ρ (t ∷ ts) (x ∷ xs)

  operands : ∀ n ρ ts → Choice (Σ Env (Actuals ρ ts))
  operands n ρ [] = hit ([] , empty′)
  operands n ρ (a ∷ ts) = do
    v , e ← evaluate n (run a ρ ▷ [])
    vs , es ← operands n ρ ts
    hit ((v ∷ vs) , given e es)

  feed : ∀ σ → Actuals ρ ts xs → Runs (run t (S.env σ ρ)) f →
    Applies f (S.env σ xs) v → Runs (run (apply-all t ts) (S.env σ ρ)) v
  feed σ empty′ p ready = p
  feed σ (given a as) p (more q qs) =
    feed σ as (λ k z → supply p (S.replay σ a) k (q k z)) qs

-- A suspension keeps the original operator, all its operands and
-- evidence for them. It can be resumed at an arbitrary substitution,
-- including one at which the callee has become a closure.
record Call (ρ : Env) (body : Term) : Set where
  constructor call
  field
    operator : Value
    arguments : Env
    resume : ∀ σ {v} → Applies (S.val σ operator) (S.env σ arguments) v →
      Runs (run body (S.env σ ρ)) v

private
  unwind : ∀ n ρ t ts → Choice (Call ρ (apply-all t ts))
  unwind n ρ (app f a) ts = unwind n ρ f (a ∷ ts)
  unwind n ρ t ts = do
    v , e ← evaluate n (run t ρ ▷ [])
    vs , es ← operands n ρ ts
    hit (call v vs (λ σ → feed σ es (S.replay σ e)))

-- Record a branch only after its guards have succeeded. The machine's
-- retry index is the index of the next row. Nested evaluations of
-- scrutinees, guards and let values still have a nonempty stack.
private
  mark : State → List ℕ → List ℕ
  mark (guards (retry _ _ (suc i) _) done _ _ ▷ []) is = i ∷ is
  mark _ is = is

  route : s ↝ u → List ℕ
  route stop = []
  route (move {s} _ e) = mark s (route e)

-- Keep successful probes even if a later guard retries. Their bindings
-- are valid in the guard that used them, never in a different row.
private
  observe : Pattern → Value → Env → List Binding → List Binding
  observe p x ρ bs with P.probe p x in e
  ... | P.found xs = entered p x xs ρ e ∷ bs
  ... | _ = bs

  record-step : State → List Binding → List Binding
  record-step (select (retry x ρ _ (arm p _ _ _)) ▷ _) = observe p x ρ
  record-step (return x ▷ guard _ p _ _ ρ ∷ _) = observe p x ρ
  record-step _ = id

  history : s ↝ u → List Binding
  history stop = []
  history (move {s} _ e) = record-step s (history e)

record Selection (s : State) : Set where
  constructor selected
  field
    body : Term
    locals : Env
    enters : s ↝ (run body locals ▷ [])
    actual : Call locals body

  open Call actual public

  path = route enters
  bindings = history enters

  continue-at : ∀ σ k → S.plug σ k s ↝ (run body (S.env σ locals) ▷ k)
  continue-at σ k = S.under σ k enters

  finishes : ∀ σ {v} → Applies (S.val σ operator) (S.env σ arguments) v →
    ∀ k → S.plug σ k s ↝ (return v ▷ k)
  finishes σ inputs k = follow (continue-at σ k) (resume σ inputs k stop)

  converts : ∀ σ {v} → Applies (S.val σ operator) (S.env σ arguments) v →
    ∀ k → Def.Converts (U.call (S.plug σ k s)) (U.call (return v ▷ k))
  converts σ inputs k = via (meet (finishes σ inputs k) stop)

  -- This equation already holds before we learn the callback.
  opened = via (meet enters stop)
  under = λ σ k → within σ k opened

private
  prepend : step s ≡ hit u → Selection u → Selection s
  prepend h (selected b ξ p c) = selected b ξ (move h p) c

  descend : Term → Bool
  descend (match _ _) = true
  descend (let-in _ _) = true
  descend _ = false

  view : ∀ s → Choice (Σ Term λ t → Σ Env λ ρ → s ≡ (run t ρ ▷ []))
  view (run t ρ ▷ []) with descend t
  ... | false = hit (t , ρ , refl)
  ... | true = miss
  view _ = miss

-- No search budget or blocked probe can justify skipping a row.
select-body : ℕ → ∀ s → Choice (Selection s)
select-body n s with view s
... | hit (t , ρ , refl) = do
  c ← unwind n ρ t []
  hit (selected t ρ stop c)
select-body zero s | miss = miss
select-body (suc n) s | miss with step s in h
... | miss = miss
... | hit u = then-match (select-body n u) λ v → hit (prepend h v)

recover : ∀ n s → Witness (select-body n s) → Selection s
recover n s = extract (select-body n s)
