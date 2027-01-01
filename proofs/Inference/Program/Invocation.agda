{-# OPTIONS --safe --without-K #-}

-- Evaluate the suffix along the *same* sequence of source labels
-- as the data machine. The witness fixes the order, multiplicity and
-- final site. There is no extra recursion allowance or sample bound.
open import Foundation
open import Data.Dickson using (Fin)
open import Inference.Program.Syntax using (module Language)
open import Inference.Program.Operands
import Inference.Program.OperandSubstitution as Sub
import Inference.Program.OperandSoundness as Sound
import Inference.Program.Returns as Returns
import Inference.Program.CallTrace as History
import Inference.Program.Replay as R

module Inference.Program.Invocation {m : ℕ} (D : Language.Program (Fin m)) (q : R.Query m)
    {plan : Returns.Shape (Fin m) (R.Query.witness q)} (s : Signature)
    (typed : Returns.Suffix.Typed (Fin m) s plan) where

open Language (Fin m) using (Term; Value; Env)
import Inference.Program.Substitution D as S
open History D q plan hiding (module Later)
open Returns (Fin m) using (Label; change; module Suffix)
open Suffix.Typed typed

private
  variable
    ℓ k : Level
    X : Set ℓ
    term : Term
    v : Value
    ρ : Env
    es : List Entry
    e′ : Entry

sites : List Entry → List Label
sites = map Entry.source

-- A position, rather than an entry alone, distinguishes repeated
-- visits to the same branch. Its remainder starts at that very call.
rest : At e′ es → List Entry
rest {es = us} here = us
rest (there i) = rest i

-- A suffix starts with the caller of that occurrence. A constant
-- family can hide a different raw machine index at the resumed call.
private
  remaining : Chain term v ρ es → (i : At e′ es) →
    Σ Value λ w → Chain term w (Entry.caller e′) (rest i)
  remaining {v = v} h@(finish _ _) here = v , h
  remaining {v = v} h@(advance _ _ _ _ _) here = v , h
  remaining (finish _ _) (there ())
  remaining (advance _ _ _ _ tail) (there i) = remaining tail i

before : At e′ es → List Label
before here = []
before (there {y = e} i) = Entry.source e ∷ before i

Frame : ∀ {ℓ} → Set ℓ → Set ℓ
Frame X = List X × Algebra X × Indices X

module Run {ℓ} {X : Set ℓ} (d : X) where
  start : List Label → List X → Algebra X → Frame X
  start [] xs f = xs , f , unchanged
  start (a ∷ as) xs f =
    let c = change (fst (snd a))
        ys , g = Eval.advance d f c xs
        zs , k′ , α = start as ys g
    in zs , k′ , (Eval.reindex d f (families c) xs ∙ α)

  answer : List Label → List X → Algebra X → X
  answer as xs f = let ys , g , _ = start as xs f in g (callback s) ys

  current : At e′ es → List X → Algebra X → Frame X
  current i = start (before i)

  resumes : ∀ (i : At e′ es) xs f → let ys , g , _ = current i xs f in
    answer (sites (rest i)) ys g ≡ answer (sites es) xs f
  resumes here xs f = refl
  resumes (there {y = e} i) xs f =
    let ys , g = Eval.advance d f (change (fst (snd (Entry.source e)))) xs in resumes i ys g

  module Typed {k} (P : ℕ → List X → X → Set k) where
    open Sound.AtIndex.AtSignature d P s public

    Initial = Input unchanged

    reached : ∀ {α xs f} (p : Input α xs f) → Chain term v ρ es → (i : At e′ es) →
      let ys , g , β = current i xs f in Σ (Input (α ∙ β) ys g) λ q′ →
        (Input.motive q′ ≡ Input.motive p) × Reindexes α β
    reached p _ here = p , refl , unit
    reached p (finish _ _) (there ())
    reached p (advance {a = _ , _ , _} h refl _ _ tail) (there i) =
      let ok = transfers (Visit.written h)
          q′ , eq , maps = reached (Step.accepts p ok) tail i
      in q′ , trans eq (Step.converts p ok) , compose-maps (Step.reindexes p ok) maps

    -- At the terminal site apply the current callback. On a tail
    -- call, derive the next input forwards and transport the returned
    -- typing judgement backwards along the checked result conversion.
    preserves : ∀ {α xs f} (input : Input α xs f) → Chain term v ρ es →
      P (count s) (Input.motive input) (answer (sites es) xs f)
    preserves p (finish {a = _ , _ , _} _ refl) = Input.direct p
    preserves {xs = xs} {f} p (advance {a = _ , _ , _} {c = c} {es = es} h refl _ _ tail) =
      let ok = transfers (Visit.written h)
          ys , g = Eval.advance d f c xs
      in subst (λ zs → P (count s) zs (answer (sites es) ys g)) (Step.converts p ok) (preserves (Step.accepts p ok) tail)

-- Rebinding data slots keeps the selected source actions. The
-- simultaneous field and function substitution can be non-injective.
module Later {ℓ k} {X : Set ℓ} (d : X) {Y : Set k} (e : Y) (r : X → Y) (base : r d ≡ e) where
  private module Map = Sub.Map {d = d} {e = e} r base

  -- Compare all fields and every replacement function at a chosen
  -- occurrence, even if the same recursive branch was selected before.
  Related : Frame X → Frame Y → Set (ℓ ⊔ k)
  Related (xs , f , α) (ys , g , β) = (map r xs ≡ ys) × Map.Preserves f g × Map.Moves α β

  prefix-law : ∀ as xs {ys f g} → map r xs ≡ ys → Map.Preserves f g →
    Related (Run.start d as xs f) (Run.start e as ys g)
  prefix-law [] xs p h = p , h , λ j ts → refl
  prefix-law (a ∷ as) xs {f = f} {g} refl h =
    let u = change (fst (snd a))
        ys , f′ = Eval.advance d f u xs
        zs , g′ = Eval.advance e g u (map r xs)
        p , q′ = Map.Along.advance {f = f} {g = g} h u xs
        _ , _ , α = Run.start d as ys f′
        p′ , h′ , on-tail = prefix-law as ys {zs} {f′} {g′} p q′
        move = Map.Along.reindex {f = f} {g = g} h (families u) xs
        target = Eval.reindex e g (families u) (map r xs)
    in p′ , h′ , λ j ts → trans (move j (α j ts)) (cong (target j) (on-tail j ts))

  module Rebound (σ : ℕ → Value) where
    private
      module H = History.Later D q plan σ
      locate : (i : At e′ es) → Σ (At (H.change e′) (map H.change es)) λ j → before i ≡ before j
      locate here = here , refl
      locate (there {y = y} i) = let j , eq = locate i in there j , cong (Entry.source y ∷_) eq

    at-step : ∀ {term′ w fs} → Chain term v ρ es → Chain term′ w (S.env σ ρ) fs →
      (i : At e′ es) → ∀ xs {ys f g} → map r xs ≡ ys → Map.Preserves f g →
      Σ (At (H.change e′) fs) λ j → (before i ≡ before j) ×
        Related (Run.current d i xs f) (Run.current e j ys g)
    at-step p q′ i xs {ys} {f} {g} eq h rewrite H.same-calls p q′ =
      let j , same = locate i
      in j , same , subst (λ as → Related (Run.current d i xs f) (Run.start e as ys g))
        same (prefix-law (before i) xs {ys} {f} {g} eq h)

  natural : ∀ as xs {f g} → Map.Preserves f g →
    r (Run.answer d as xs f) ≡ Run.answer e as (map r xs) g
  natural as xs {f} {g} h =
    let ys , f′ , _ = Run.start d as xs f
        zs , g′ , _ = Run.start e as (map r xs) g
        p , q′ , _ = prefix-law as xs {map r xs} {f} {g} refl h
    in trans (q′ (callback s) ys) (cong (g′ (callback s)) p)

  commutes : ∀ σ {term′ w fs} → Chain term v ρ es →
    Chain term′ w (S.env σ ρ) fs → ∀ xs {f g} → Map.Preserves f g →
    r (Run.answer d (sites es) xs f) ≡ Run.answer e (sites fs) (map r xs) g
  commutes {es = es} σ p q′ xs {f} {g} h rewrite History.Later.same-sites D q plan σ p q′ =
    natural (sites es) xs {f} {g} h

module Free = Sound.Free s

expression : List Label → Expr
expression as = Run.answer absent as (variables (count s)) use

source : Chain term v ρ es → Has (operations s) (count s) (expression (sites es)) (count s) (result s)
source {es = es} h = subst (λ ps → Has (operations s) (count s) (expression (sites es)) (count s) ps)
  (Free.declared formed) (Run.Typed.preserves absent Free.Member Free.initial h)

private
  module Substitute {ℓ} {X : Set ℓ} (d : X) (xs : List X) (f : Algebra X) where
    module I = Sub.Instantiate d f xs []
    evaluate = Eval.value d f xs
    module N = Later absent d evaluate refl

    specialize : length xs ≡ count s → ∀ as →
      evaluate (expression as) ≡ Run.answer d as xs f
    specialize l as = trans (N.natural as (variables (count s)) {use} {f} I.interprets)
      (cong (λ ys → Run.answer d as ys f) (I.supplied l))

-- Substituting into the synthesized source term computes exactly
-- what threading the live values and functions through the calls does.
module Applied {term : Term} {v : Value} {ρ : Env} {es : List Entry} (h : Chain term v ρ es) where
  actual = expression (sites es)
  derivation = source h

  module With {ℓ k} {X : Set ℓ} (d : X) (P : ℕ → List X → X → Set k)
      {xs : List X} {f : Algebra X} (p : Run.Typed.Initial d P xs f) where
    private
      open Substitute d xs f
      module T = Run.Typed d P
    inferred = T.Input.motive p
    value = Run.answer d (sites es) xs f
    -- Two independent typings. The first substitutes into the open
    -- source derivation. The second follows the successive calls.
    from-source : P (count s) inferred (evaluate actual)
    from-source = T.Step.instantiate p derivation

    preserves : P (count s) inferred value
    preserves = T.preserves p h

    computes : evaluate actual ≡ value
    computes = specialize (T.Input.arity-ok p) (sites es)

    module AtStep {event : Entry} (i : At event es) where
      fields = fst (Run.current d i xs f)
      operations-at = fst (snd (Run.current d i xs f))
      reindexed = snd (snd (Run.current d i xs f))
      symbolic = Run.current absent i (variables (count s)) use
      instantiated : N.Related symbolic (fields , operations-at , reindexed)
      instantiated = N.prefix-law (before i) (variables (count s)) {xs} {use} {f}
        (I.supplied (T.Input.arity-ok p)) I.interprets
      checked = fst (T.reached p h i)
      same-motive : T.Input.motive checked ≡ inferred
      same-motive = fst (snd (T.reached p h i))
      domains : T.Reindexes unchanged reindexed
      domains = snd (snd (T.reached p h i))
      same-result : Run.answer d (sites (rest i)) fields operations-at ≡ value
      same-result = Run.resumes d i xs f

      -- Substitute the current frame into just the remaining source,
      -- or the initial frame into the whole source. Both routes type
      -- the expression at the original target and give the same value.
      residual = expression (sites (rest i))
      residual-typed = source (snd (remaining h i))
      private module Here = Substitute d fields operations-at
      from-here : P (count s) inferred (Here.evaluate residual)
      from-here = subst (λ ps → P (count s) ps (Here.evaluate residual)) same-motive
        (T.Step.instantiate checked residual-typed)

      same-source : Here.evaluate residual ≡ evaluate actual
      same-source = trans (Here.specialize (T.Input.arity-ok checked) (sites (rest i)))
        (trans same-result (sym computes))
