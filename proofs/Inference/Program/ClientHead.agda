{-# OPTIONS --safe --without-K #-}

-- Observe head evaluation without evaluating the argument of a call
-- first. A denied call stays suspended. Its caller can still discard
-- the result, bind it or demand it again. See Demand for the order.
open import Foundation
open import Arithmetic.Natural using (_≤_)
open import Data.Dickson using (Fin)
open import Inference.Program.Syntax
import Evidence.Matrix as M

module Inference.Program.ClientHead (m : ℕ) where

private Name = Fin m
open Language Name hiding (result)
open import Inference.Program.HeadSyntax Name
open BodyMap Name

import Inference.Program.Script m as S
open S hiding (required)

private
  variable
    A : Set

-- A suspended function still owns the rest of the application.
-- Keep both its residual and the delayed argument in scope.
pending-call : Arg → Arg → Script Head
pending-call x t = held (delay (app (var 0) (var 1)) (t ∷ x ∷ []))

save : Script Head → Script Arg
save s = handle s (give ∘ now) give waiting

-- A stuck discriminating test leaves the whole ordered match
-- suspended. A committed body already has its own residual.
freeze : Arg → Script Head → Script Head
freeze l s = handle s give held (held l)

second : Script Outcome → Outcome → Script Outcome
second q reject = give reject
second q (accept xs) = q >>= λ z → give (extend xs z)

rebuild : Arg → Arg × Arg → Script (Arg × Arg)
rebuild l (a , b) = give (a , now (record′ tuple l b))

residual : List ℤ → ℤ → Script Outcome
residual xs i with M.present i xs
... | yes _ = give reject
... | no _ = waiting

same-kind : Pair → Pair → Script Outcome → Script Outcome
same-kind tuple tuple a = a
same-kind item item a = a
same-kind _ _ _ = waiting

same-side : Side → Side → Script Outcome → Script Outcome
same-side left left a = a
same-side right right a = a
same-side _ _ _ = give reject

-- One unit of credit exposes one layer of a request. The same
-- constructors produce the actual interpreter and its extension
-- proof, including both alternatives of an unavailable definition.
data Task : Set → Set₁ where
  compute : ℕ → Request → Task Head
  attempt : Pattern → Arg → Task Outcome
  locate : FieldOrder → Arg → Arg → Task (Arg × Arg)
  project : Pattern → Arg → Task Outcome

open Layer Task using (Step; constant; sub; map′; consult; on-result; _then′_; module Search)
open Step using (build)

evaluate′ : ℕ → Request → Step Head
evaluate′ i j = sub (compute i j)

saved-head : Step Head → Step Arg
saved-head = map′ save (λ h → handled h (λ _ → returned) (λ _ → returned) stuck)

frozen-match : Arg → Step Head → Step Head
frozen-match l = map′ (freeze l) (λ h → handled h (λ _ → returned) (λ _ → deferred) deferred)

kind-step : ∀ i j {s t} → s ⊑ t → same-kind i j s ⊑ same-kind i j t
kind-step item item h = h
kind-step tuple tuple h = h
kind-step tuple item _ = stuck
kind-step item tuple _ = stuck

side-step : ∀ i j {s t} → s ⊑ t → same-side i j s ⊑ same-side i j t
side-step left left h = h
side-step right right h = h
side-step left right _ = returned
side-step right left _ = returned

remaining : ∀ o {s t} → s ⊑ t → second s o ⊑ second t o
remaining reject _ = returned
remaining (accept _) p = sequence p (λ _ → returned)

columns′ : Pattern → Pattern → Arg × Arg → Step Outcome
columns′ p q (x , y) = sub (project p x) then′ λ o →
  map′ (λ s → second s o) (remaining o) (sub (project q y))

further′ : FieldOrder → Arg → Head → Step (Arg × Arg)
further′ dir l (record′ tuple x y) = sub (locate dir x y) then′ λ z → constant (rebuild l z)
further′ _ _ _ = constant waiting

-- Classify the head as seen *before* a later substitution. In
-- particular a slot that will become a pair cannot be projected yet.
data View : Pattern → Arg → Set where
  annotation : ∀ {a p l} → View (annotated a p) l
  skip : ∀ {b l} → View (discard b) l
  keep : ∀ {l} → View bind l
  outside : ∀ {i xs j} → View (number i) (now (scalar (other xs j)))
  numeric : ∀ {i j} → View (number i) (now (scalar (lit j)))
  boolean : ∀ {b c} → View (test b) (now (scalar (flag c)))
  nil-view : View empty (now (scalar none))
  item-view : ∀ {x y} → View empty (now (record′ item x y))
  no-item : ∀ {o p q} → View (ordered o item p q) (now (scalar none))
  side-view : ∀ {i j p l} → View (tag i p) (now (case′ j l))
  pair-view : ∀ {o k j p q l h} → View (ordered o k p q) (now (record′ j l h))
  unknown : ∀ {p l} → View p l

view : ∀ p l → View p l
view (annotated _ _) _ = annotation
view (discard _) _ = skip
view bind _ = keep
view (number _) (now (scalar (other _ _))) = outside
view (number _) (now (scalar (lit _))) = numeric
view (test _) (now (scalar (flag _))) = boolean
view empty (now (scalar none)) = nil-view
view empty (now (record′ item _ _)) = item-view
view (tag _ _) (now (case′ _ _)) = side-view
view (ordered _ _ _ _) (now (record′ _ _ _)) = pair-view
view (ordered _ item _ _) (now (scalar none)) = no-item
view _ _ = unknown

perform : ∀ {p l} → View p l → Step Outcome
perform (annotation {p = p} {l}) = sub (attempt p l)
perform skip = constant (give (accept []))
perform (keep {l}) = constant (give (accept (l ∷ [])))
perform (outside {i} {xs}) = constant (residual xs i)
perform (numeric {i} {j}) = constant (give (literal (M.matches (M.int i) j)))
perform (boolean {b} {c}) = constant (give (literal (M.matches (M.bool b) c)))
perform nil-view = constant (give (accept []))
perform item-view = constant (give reject)
perform no-item = constant (give reject)
perform (side-view {i} {j} {p} {x}) = map′ (same-side i j) (side-step i j) (sub (project p x))
perform (pair-view {dir} {k} {j} {p} {q} {l} {h}) =
  map′ (same-kind k j) (kind-step k j) (sub (locate dir l h) then′ columns′ p q)
perform unknown = constant waiting

expand : Task A → Step A
expand (compute _ (force (now v))) = constant (give v)
expand (compute _ (force (delay (var i) ρ))) with at i ρ
... | hit l = evaluate′ 0 (force l)
... | miss = constant waiting
expand (compute _ (force (delay (integer z) _))) = constant (give (scalar (lit z)))
expand (compute _ (force (delay (bit b) _))) = constant (give (scalar (flag b)))
expand (compute _ (force (delay sole _))) = constant (give (scalar one))
expand (compute _ (force (delay (nil _) _))) = constant (give (scalar none))
expand (compute _ (force (delay (put k x y) ρ))) = constant (give (record′ k (delay x ρ) (delay y ρ)))
expand (compute _ (force (delay (inject s _ x) ρ))) = constant (give (case′ s (delay x ρ)))
expand (compute _ (force (delay (grow _ _ s x) ρ))) = constant (give (case′ s (delay x ρ)))
expand (compute _ (force (delay (lam _ t) ρ))) = constant (give (function t ρ))
expand (compute _ (force (delay (entry f) _))) = constant (give (scalar (global f)))
expand (compute _ (force (delay (app t x) ρ))) =
  on-result (evaluate′ 0 (run t ρ)) (λ v → evaluate′ 0 (apply v (delay x ρ)))
    (pending-call (delay x ρ)) waiting
expand (compute _ (force (delay (invoke f []) ρ))) =
  consult f (λ t → evaluate′ 0 (run t [])) (delay (invoke f []) [])
expand (compute _ (force (delay (invoke f (x ∷ xs)) ρ))) =
  evaluate′ 0 (run (apply-all (app (entry f) x) xs) ρ)
expand (compute _ (force (delay (let-in x t) ρ))) =
  saved-head (evaluate′ 0 (run x ρ)) then′ λ l → evaluate′ 0 (run t (l ∷ ρ))
expand (compute _ (force l@(delay (match x bs) ρ))) =
  frozen-match l (saved-head (evaluate′ 0 (run x ρ)) then′ λ a → evaluate′ 0 (select (restart a ρ bs)))
expand (compute _ (apply (function t ρ) l)) = evaluate′ 0 (run t (l ∷ ρ))
expand (compute _ (apply (scalar (global f)) l)) =
  consult f (λ t → evaluate′ 0 (run t (l ∷ []))) (delay (app (entry f) (var 0)) (l ∷ []))
expand (compute _ (apply v@(scalar (neutral _)) l)) = constant (pending-call l (now v))
expand (compute _ (apply _ _)) = constant waiting
expand (compute _ (select (restart a ρ end))) = constant waiting
expand (compute i (select (restart a ρ (arm p gs t bs)))) =
  sub (attempt p a) then′ λ o → evaluate′ (next i o) (choose (restart a ρ bs) gs t ρ o)
expand (compute i (guards r done t ρ)) = map′ (committed i) record-row (evaluate′ 0 (run t ρ))
expand (compute i (guards r (check p x gs) t ρ)) =
  saved-head (evaluate′ 0 (run x ρ)) then′ λ a →
  sub (attempt p a) then′ λ o → evaluate′ (next i o) (choose r gs t ρ o)

expand (attempt p l) = perform (view p l)

expand (locate direct-order x y) = constant (give (x , y))
expand (locate reverse-order x y) = constant (give (y , x))
expand (locate (further dir) l h) = on-result (evaluate′ 0 (force h)) (further′ dir l) (λ _ → waiting) waiting
expand (project p l) with omitted? p
... | yes _ = constant (give (accept []))
... | no _ = saved-head (evaluate′ 0 (force l)) then′ λ a → sub (attempt p a)

module Credit = Search expand

evaluate : ℕ → ℕ → Request → Script Head
evaluate d i j = Credit.run d (compute i j)

test-arg = λ d p a → Credit.run d (attempt p a)
inspect = λ d p v → test-arg d p (now v)
column′ = λ d p a → Credit.run d (project p a)
route = λ d dir l h → Credit.run d (locate dir l h)
columns = λ d p q z → build (columns′ p q z) (Credit.run d)
descend′ = λ d dir l v → build (further′ dir l v) (Credit.run d)

-- Image::whnf_in tests the fallback of a stuck two-row match
-- once, after reduce_head, to recognize a type-level predicate.
-- The program grammar has no Empty type as a value. The first
-- probe can demand definitions but can never trigger the second.
fallback : Arg → Choice (Term × Bindings)
fallback (delay (match _ (arm _ done _ (arm wild done t end))) ρ) = hit (t , ρ)
fallback _ = miss

probe-step : Arg → Step Head
probe-step a with fallback a
... | hit (t , ρ) =
  map′ (λ q → handle q (λ _ → held a) (λ _ → held a) (held a))
    (λ h → handled h (λ _ → deferred) (λ _ → deferred) deferred) (evaluate′ 0 (run t ρ))
... | miss = constant (held a)

probe-fallback : ℕ → Arg → Script Head
probe-fallback d a = build (probe-step a) (Credit.run d)

at-head : ℕ → Request → Script Head
at-head d q = handle (evaluate d 0 q) give (probe-fallback d) waiting

longer : ∀ {n k} → n ≤ k → ∀ j → at-head n j ⊑ at-head k j
longer h j = handled (Credit.grows h (compute 0 j)) (λ _ → returned)
  (λ a → Step.respects (probe-step a) (Credit.grows h)) stuck

-- The only definition-dependent input to a client observation is the
-- policy's partial map. Any two programs may share this observation.
observe : Bodies → ℕ → Env → Term → Choice (Report Head)
observe δ n ρ t = read δ (at-head n (run t (from-env ρ)))

-- A common reporting vocabulary even when the hidden program changes.
module Snapshot where
  -- Head observations must not force stored fields. Distinguish an
  -- opaque nullary call from its function value, and a suspended match
  -- from an application whose function is that match.
  data Shape : Set where
    atom : Value → Shape
    product-head : Pair → Shape
    case-head : Side → Shape
    closure-head : Shape
    pending : Value → ℕ → Shape
    matching : ℕ → Shape
    unknown-head : Shape

  private
    shape : Head → Shape
    shape (scalar v) = atom v
    shape (record′ k _ _) = product-head k
    shape (case′ s _) = case-head s
    shape (function _ _) = closure-head

    spine : ℕ → Arg → Shape
    spine n (delay (invoke f []) _) = pending (global f) n
    spine n (delay (app (entry f) _) _) = pending (global f) (suc n)
    spine n (delay (app (var 0) (var 1)) (t ∷ _ ∷ [])) = spine (suc n) t
    spine n (delay (match _ _) _) = matching n
    spine n (now (scalar v)) = pending v n
    spine _ _ = unknown-head

    form : Reply Head → Shape
    form (answer a) = shape a
    form (paused a) = spine 0 a
    form blocked = unknown-head

  summarize : Report Head → Log × Shape
  summarize (xs , a) = xs , form a
