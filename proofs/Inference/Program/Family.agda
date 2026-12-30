{-# OPTIONS --safe --without-K #-}

-- The result of a match may be a proof whose endpoints depend on
-- the scrutinee. Keep the two endpoints fixed and erase only the
-- outer refl in each leaf of the witness tree. Check the resulting
-- conversions on an exhaustive symbolic partition of the caller.
open import Foundation
open import Data.Dickson using (Fin)
open import Inference.Program.Syntax
open import Inference.Program.Patterns using (free; from-fields)
open import Inference.Program.Flow using (Table)
import Inference.Program.Replay as R

module Inference.Program.Family {m : ℕ} (D : Language.Program (Fin m))
    (direct : Table m) (q : R.Query m) where

open Language (Fin m)
open R.Query q hiding (ρ)
open R.Review m D direct q using (module AtInputs; Typed; module Typed; typecheck)
open import Inference.Program.Machine D
open import Inference.Program.Execution D
open import Inference.Program.Readback (Fin m) using (Data)
open import Inference.Program.Rank D hiding (lhs; rhs; related)
open import Inference.Program.Literals D using (support)
open import Inference.Program.Partition D (support left-end right-end witness)
open import Inference.Program.Conversion D using (module Endpoints)
open import Evidence.Decision using (Witness; extract)
open import Evidence.Matrix using (gather)
import Inference.Program.Substitution D as S
import Inference.Program.Decision D direct as A
import Inference.Program.Simulation D as Sim
import Inference.Program.Demand D as W
import Data.Decision as C

private
  _>>=_ = then-match

  verify-cell : Typed → ℕ → ∀ ρ → Choice (AtInputs.Evidence ρ × AtInputs.Claim ρ)
  verify-cell t fuel ρ = do
    e ← AtInputs.run-checked ρ t fuel
    valid e (AtInputs.decide ρ e)
    where
    open AtInputs ρ
    valid : Evidence → Dec Claim → Choice (Evidence × Claim)
    valid e (yes p) = hit (e , p)
    valid e (no _) = miss

  All : List Env → Set
  All = C.All (λ ρ → AtInputs.Evidence ρ × AtInputs.Claim ρ)

record Proof (d : ℕ) : Set where
  constructor certified
  field
    typed : Typed
    covered : All (inputs d types)

search : ∀ d → ℕ → Choice (Proof d)
search d fuel = do
  t ← typecheck
  c ← gather (verify-cell t fuel) (inputs d types)
  hit (certified t c)

verify : ∀ d fuel → Witness (search d fuel) → Proof d
verify d fuel = extract (search d fuel)

-- No fuel, row number or depth bound on these runs.
RunsAt : Env → Value → Set
RunsAt ρ v = let steps = λ t → (run t ρ ▷ []) ↝ (return v ▷ [])
             in steps left-end × steps right-end × steps witness

module Sound {d} (proof : Proof d) where
  open Proof proof
  module Total = Typed.Total typed

  private
    specialize : ∀ σ ρ → AtInputs.Evidence ρ × AtInputs.Claim ρ →
      Σ Value (RunsAt (S.env σ ρ))
    specialize σ ρ (e , claim) = Leaf.later (refl-argument e) claim σ
      where open AtInputs ρ

  all-inputs : ∀ {ρ ξ} → Envs base Γ ρ ξ → Σ Value (RunsAt ρ)
  all-inputs e with cover d types e
  ... | sample , p , σ , refl = specialize σ sample (covered p)

  -- Reconcile the branch derivations with the higher-order theorem.
  -- No assumptions of equality or proof irrelevance on callbacks.
  related : ∀ {ρ ξ} → (e : Envs base Γ ρ ξ) → ∀ {v w} → RunsAt ρ v → RunsAt ξ w → Related carrier v w
  related e (_ , _ , p) (_ , _ , q) = Total.results (Typed.witness-ok typed) e p q

  private
    common : A.Ground carrier → ∀ {ρ} → Envs base Γ ρ ρ → Σ Value λ v → RunsAt ρ v × Data v
    common g e with all-inputs e
    ... | v , paths = v , paths , fst (A.observe carrier g (related e paths paths))

  -- Conversion of all three instantiated terms is weaker than
  -- conversion in the presence of neutral parameters.
  pointwise : A.Ground carrier → R.Review.Pointwise m D direct q
  pointwise g ρ e with common g e
  ... | v , (l , r , z) , _ , h =
    Endpoints.agrees l z h h refl , Endpoints.agrees r z h h refl

  -- The same result for the head evaluator on any aligned delayed
  -- substitution, e.g. a tail that will only be forced by a later test.
  head-result : A.Ground carrier → ∀ {ρ θ} → Envs base Γ ρ ρ → Sim.Aligned ρ θ →
    Σ Value λ v → W.Reads (W.run left-end θ) v × W.Reads (W.run right-end θ) v × W.Reads (W.run witness θ) v
  head-result g e h with common g e
  ... | v , (p , q , z) , data′ =
    v , Sim.demand p data′ h , Sim.demand q data′ h , Sim.demand z data′ h

-- A negative checker diagnostic alone does not refute a motive.
-- Require a typed counterexample and distinct replayed endpoints.
Valid : Set
Valid = ∀ ρ → Envs base Γ ρ ρ → Σ Value (RunsAt ρ)

valid : ∀ {d} → Proof d → Valid
valid p _ e = Sound.all-inputs p e

private
  data-value : ∀ a v → Choice (Related a v v)
  data-value int (lit i) = hit (scalar i)
  data-value bool (flag b) = hit (scalar b)
  data-value unit one = hit trivial
  data-value (list _) none = hit empty′
  data-value (list a) (pack item x y) = do
    l ← data-value a x
    r ← data-value (list a) y
    hit (cell′ l r)
  data-value (product a b) (pack tuple x y) = do
    l ← data-value a x
    r ← data-value b y
    hit (pair′ l r)
  data-value (sum a _) (wrap left x) = do
    l ← data-value a x
    hit (first′ l)
  data-value (sum _ b) (wrap right x) = do
    r ← data-value b x
    hit (second′ r)
  data-value _ _ = miss

  -- The outer caller has only free origins. Let bindings can also
  -- remember where each component came from. Reconstruct only facts
  -- about the data supplied, never a recursive descent.
  provenance : ∀ g a x → Choice (Holds g base (mark a x x))
  provenance free _ _ = hit tt
  provenance (from-fields g h) (product a b) (pack tuple x y) = do
    l ← provenance g a x
    r ← provenance h b y
    hit (l , r)
  provenance (from-fields g h) (list a) (pack item x y) = do
    l ← provenance g a x
    r ← provenance h (list a) y
    hit (l , r)
  provenance (from-fields g _) (sum a _) (wrap left x) = provenance g a x
  provenance (from-fields g _) (sum _ b) (wrap right x) = provenance g b x
  provenance _ _ _ = miss

-- A sufficient check for closed data, shared by the sample runner,
-- counterexample search and local kernel instantiation. Higher-order
-- assignments still use Envs directly.
data-env : ∀ Ξ ρ → Choice (Envs base Ξ ρ ρ)
data-env [] [] = hit nil′
data-env ((a , g) ∷ Ξ) (x ∷ xs) = do
  h ← data-value a x
  p ← provenance g a x
  t ← data-env Ξ xs
  hit (extend h p t)
data-env _ _ = miss

suggest : ℕ → Env → Assignment
suggest d = propose d types

module Sample (ρ : Env) where
  open AtInputs ρ public

  assigned : Witness (data-env Γ ρ) → Envs base Γ ρ ρ
  assigned = extract (data-env Γ ρ)

  counterexample : Envs base Γ ρ ρ → Evidence → ¬ Claim → ¬ Valid
  counterexample h e refute all with all ρ h
  ... | v , p , r , w =
    let z = refl-argument e
        agrees = λ {t} (a : Run (start t)) (s : start t ↝ (return v ▷ [])) →
          Endpoints.agrees (path a) (path z) (snd (output a)) (snd (output z))
            (trans (unique (path a) s) (sym (unique (path z) w)))
    in refute (agrees (lhs e) p , agrees (rhs e) r)

-- A rejected program can agree on every externally supplied sample.
-- Search independently, returning the actual assignment and the three
-- checked runs. Exhausting this search proves nothing in either direction.
record Counterexample : Set where
  constructor found
  field
    input-values : Env
    well-typed : Envs base Γ input-values input-values
    observed : AtInputs.Evidence input-values
    different : ¬ AtInputs.Claim input-values

  invalid : ¬ Valid
  invalid = Sample.counterexample input-values well-typed observed different

private
  attempt : Typed → ℕ → Env → Choice Counterexample
  attempt t fuel ρ = do
    h ← data-env Γ ρ
    e ← AtInputs.run-checked ρ t fuel
    failed h e (AtInputs.decide ρ e)
    where
    open AtInputs ρ
    failed : Envs base Γ ρ ρ → Evidence → Dec Claim → Choice Counterexample
    failed _ _ (yes _) = miss
    failed h e (no k) = hit (found ρ h e k)

  inspect : Typed → ℕ → List Env → Choice Counterexample
  inspect _ _ [] = miss
  inspect t fuel (ρ ∷ rest) with attempt t fuel ρ
  ... | hit c = hit c
  ... | miss = inspect t fuel rest

  disprove : ℕ → ℕ → Choice Counterexample
  disprove d fuel = then-match typecheck λ t → inspect t fuel (candidates d types)

find : ∀ d fuel → Witness (disprove d fuel) → Counterexample
find d fuel = extract (disprove d fuel)
