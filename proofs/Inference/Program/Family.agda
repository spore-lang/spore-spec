{-# OPTIONS --safe --without-K #-}

-- Exposing an arm changes its control flow. Derive the common query
-- theorem directly from lexical conversion when possible. A symbolic
-- partition can still show pointwise agreement in the absence of an
-- open conversion, including at a blocked guard.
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
open R.Review m D direct q using (module AtInputs; Typed; module Typed; typecheck; proven)
open R.Review m D direct q public using (RunsAt) renaming (Universal to Proof)
open import Inference.Program.Machine D
open import Inference.Program.Execution D
open import Inference.Program.Readback (Fin m) using (Data)
open import Inference.Program.Rank D hiding (lhs; rhs; related)
open import Inference.Program.Literals D using (support)
import Inference.Program.Partition D as Split
open Split (support left-end right-end witness) using (Assignment; module Examples; candidates)
open import Inference.Program.Conversion D using (module Endpoints)
open import Evidence.Decision using (Witness; extract)
open import Evidence.Matrix using (gather)
import Inference.Program.Decision D direct as A
import Inference.Program.Simulation D as Sim
import Inference.Program.Demand D as W
import Data.Decision as C
import Inference.Program.Binary D as Binary
import Inference.Program.Guarded D direct q as G
import Inference.Program.Opening D direct q as O

private
  _>>=_ = then-match

  All : List Env → Set
  All = C.All G.Cell

  -- Constructor shape alone can settle a guard. Leave all integer
  -- payloads arbitrary in that case. If needed, split on the program's
  -- literals as well. Both searches must cover all substitutions.
  module Partition (ks : List ℤ) (d : ℕ) (t : Typed) where
    open Split ks using (inputs; cover)
    module Total = Typed.Total t

    all-inputs : All (inputs d types) → ∀ {ρ ξ} → Envs base Γ ρ ξ → Σ Value (RunsAt ρ)
    all-inputs covered e with cover d types e
    ... | sample , p , σ , refl with Total.evaluate (Typed.witness-ok t) e
    ...   | yield v _ path′ _ _ =
      let z = complete path′
          l , r = G.apply-cell (covered p) σ e z
            (Total.terminates (Typed.lhs-ok t) e) (Total.terminates (Typed.rhs-ok t) e)
      in v , l , r , z

    verify : ℕ → Choice Proof
    verify fuel = do
      c ← gather (G.Check.verify t fuel) (inputs d types)
      hit (proven t (all-inputs c))

  derive : ℕ → ℕ → Typed → Choice Proof
  derive d fuel t with O.Review.derive fuel t
  ... | hit p = hit p
  ... | miss with Partition.verify [] d t fuel
  ...   | hit p = hit p
  ...   | miss = Partition.verify (support left-end right-end witness) d t fuel

search : ℕ → ℕ → Choice Proof
search d fuel = then-match typecheck (derive d fuel)

verify : ∀ d fuel → Witness (search d fuel) → Proof
verify d fuel = extract (search d fuel)

-- Reuse an endpoint theorem for a different expression only after
-- checking that expression against the common endpoint. This produces
-- pointwise evidence. It cannot prove an open conversion at a leaf.
module Via {other : Term}
    (original : R.Review.Universal m D direct (R.query types carrier left-end right-end other))
    (replacement : R.Review.Universal m D direct (R.query types carrier right-end right-end witness)) where
  private
    open R.Review.Universal original using () renaming (typed to first-types; all-inputs to first-run)
    open R.Review.Universal replacement using () renaming (typed to last-types; all-inputs to last-run)
    open R.Review.Typed first-types using (definitions-ok; decreasing; lhs-ok; rhs-ok)
    open R.Review.Typed last-types using (witness-ok)

    all : ∀ {ρ ξ} → Envs base Γ ρ ξ → Σ Value (RunsAt ρ)
    all e with first-run e | last-run e
    ... | v , x , y , _ | w , _ , r , z with unique y r
    ...   | refl = v , x , y , z

  universal : Proof
  universal = proven (R.Review.checked-query definitions-ok decreasing lhs-ok rhs-ok witness-ok) all

module Sound (proof : Proof) where
  open Proof proof public using (all-inputs)
  open Proof proof using (typed)
  module Total = Typed.Total typed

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

valid : Proof → Valid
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
  data-value (tree a _) (wrap left x) = do
    h ← data-value a x
    hit (tip h)
  data-value (tree a bool) (Binary.fork l r) = do
    p ← data-value (tree a bool) l
    q′ ← data-value (tree a bool) r
    hit (Binary.paired {a = a} p q′)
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

suggest : ∀ {A : Set} → ℕ → List Ty → Env → (Assignment → Choice A) → Choice A
suggest = Examples.propose

module Sample (ρ : Env) where
  open AtInputs ρ public

  assigned : Witness (data-env Γ ρ) → Envs base Γ ρ ρ
  assigned = extract (data-env Γ ρ)

  disagrees : Evidence → ¬ Claim → ¬ (Σ Value (RunsAt ρ))
  disagrees e refute (v , p , r , w) =
    let z = refl-argument e
        agrees = λ {t} (a : Run (start t)) (s : start t ↝ (return v ▷ [])) →
          Endpoints.agrees (path a) (path z) (snd (output a)) (snd (output z))
            (trans (unique (path a) s) (sym (unique (path z) w)))
    in refute (agrees (lhs e) p , agrees (rhs e) r)

  counterexample : Envs base Γ ρ ρ → Evidence → ¬ Claim → ¬ Valid
  counterexample h e refute all = disagrees e refute (all ρ h)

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

  conflict : ¬ (Σ Value (RunsAt input-values))
  conflict = Sample.disagrees input-values observed different

  invalid : ¬ Valid
  invalid all = conflict (all input-values well-typed)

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
