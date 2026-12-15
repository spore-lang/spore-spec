{-# OPTIONS --safe --without-K #-}

open import Effects.Tree

module Erasure.Constraints (S : Signature) where

open import Foundation
open import Erasure.Closure S
import Erasure.Demand as Demand

private
  variable
    A B X : Ty

-- Vertices can be entry points, intermediate producers or imported slots.
-- An import can be a higher-order value. Its implementation is not needed
-- to derive the graph of the current module.
module Program (V : Set) (type input-type : V → Ty)
               (body : (v : V) → Code.Expr V type (input-type v) (type v))
               (export : V → Set)
               (nodes : List V) (covers : (v : V) → At v nodes) where
  open Code V type

  edge : V → V → Set
  edge u = Needs (reads (body u))

  module Graph = Demand V export edge nodes covers
  open Graph using (Need; Closed; least; unread; solves)
  open Closed

  -- This proof is also a calling convention for the generated code.
  -- It supplies a target location for every read, including reads
  -- nested inside a closure or either arm of a test.
  ready : ∀ {D v} → Closed D → D v → Covered D (reads (body v))
  ready closed p n = follow closed p n

  entry : (σ : Target Need) (v : V) → export v →
          Val thin (input-type v) → Tree S (Val thin (type v))
  entry σ v p = compile σ (body v) (ready solves (seeds solves p))

  preserves : (ρ : Source) (σ : Target Need) → Matches ρ σ →
              (v : V) (p : export v) {x : Val full (input-type v)}
              {y : Val thin (input-type v)} → Agree (input-type v) x y →
              Rel (Agree (type v)) (eval ρ (body v) x) (entry σ v p y)
  preserves ρ σ ok v p = Simulation.related ρ σ ok (body v) (ready solves (seeds solves p))

  -- An explicit erasure promise is checked for *every* producer. Least
  -- demand is only used after this judgment has been established.
  module Promise (allowed : V → Set) where
    record Valid : Set where
      field
        public-input : ∀ v → export v → allowed v
        all-bodies : ∀ v → Covered allowed (reads (body v))

    data Fault : Set where
      published : ∀ u → export u → ¬ allowed u → Fault
      hidden-read : ∀ u v → edge u v → ¬ allowed v → Fault

    excludes : Fault → ¬ Valid
    excludes (published u p no-u) ok = no-u (Valid.public-input ok u p)
    excludes (hidden-read u v e no-v) ok = no-v (Valid.all-bodies ok u e)

    legal : Valid → Closed allowed
    seeds (legal ok) = Valid.public-input ok _
    follow (legal ok) {x} _ = Valid.all-bodies ok x

    cannot-demand : Valid → ∀ v → ¬ allowed v → ¬ Need v
    cannot-demand ok v absent p = absent (least (legal ok) p)

    -- Search an actual input tree, returning the read which broke the
    -- promise. This step does not consult exports or reachability.
    inspect : ((v : V) → Dec (allowed v)) → (xs : Inputs) →
              Covered allowed xs ⊎ (Σ V λ v → Needs xs v × (¬ allowed v))
    inspect dec none = inl λ ()
    inspect dec (at v) with dec v
    ... | yes p = inl λ { refl → p }
    ... | no np = inr (v , refl , np)
    inspect dec (both l r) with inspect dec l | inspect dec r
    ... | inr (v , e , bad) | _ = inr (v , inl e , bad)
    ... | _ | inr (v , e , bad) = inr (v , inr e , bad)
    ... | inl f | inl g = inl λ { (inl n) → f n ; (inr n) → g n }

    Checked : V → Set
    Checked v = (export v → allowed v) × Covered allowed (reads (body v))

    module Audit (legal? : (v : V) → Dec (allowed v))
                 (export? : (v : V) → Dec (export v)) where
      check-one : (u : V) → Checked u ⊎ Fault
      check-one u with inspect legal? (reads (body u))
      ... | inr (v , e , bad) = inr (hidden-read u v e bad)
      ... | inl f with export? u | legal? u
      ...   | yes p | no np = inr (published u p np)
      ...   | _ | yes a = inl ((λ _ → a) , f)
      ...   | no n | _ = inl ((λ e → abort (n e)) , f)

      check-all : (xs : List V) → ((v : V) → At v xs → Checked v) ⊎ Fault
      check-all [] = inl λ v ()
      check-all (u ∷ vs) with check-one u | check-all vs
      ... | inr f | _ = inr f
      ... | _ | inr f = inr f
      ... | inl a | inl k = inl λ { .u here → a ; v (there i) → k v i }

      verify : Valid ⊎ Fault
      verify with check-all nodes
      ... | inr f = inr f
      ... | inl ok = inl record
        { public-input = λ v → fst (ok v (covers v))
        ; all-bodies = λ v → snd (ok v (covers v))
        }

  module Infer (eq? : (u v : V) → Dec (u ≡ v)) (export? : (v : V) → Dec (export v)) where
    read? : (xs : Inputs) (v : V) → Dec (Needs xs v)
    read? none v = no λ ()
    read? (at u) v = eq? u v
    read? (both l r) v with read? l v | read? r v
    ... | yes p | _ = yes (inl p)
    ... | _ | yes p = yes (inr p)
    ... | no p | no q = no λ { (inl e) → p e ; (inr e) → q e }

    module Solver = Graph.Solve eq? export? (λ u → read? (reads (body u)))

    allocate : (v : V) → Dec (Need v)
    allocate = Solver.need?

    -- A slot not selected by the least solution can never be used by
    -- the generated code of any demanded producer.
    absent : ∀ {u v} → Need u → ¬ Need v → ¬ edge u v
    absent p n e = unread n e p

  -- An independently compiled consumer can be linked with any valid
  -- layout. At a ground observation the two target runs agree directly,
  -- including their requests, even if one keeps extra implementation slots.
  compare : ∀ {O : Set} {D E : V → Set}
            (ρ : Source) (σ : Target D) (τ : Target E) → Matches ρ σ → Matches ρ τ →
            (t : Expr X (atom O)) (hs : Covered D (reads t)) (ht : Covered E (reads t)) →
            {x : Val full X} {y z : Val thin X} → Agree X x y → Agree X x z →
            compile σ t hs y ≈ compile τ t ht z
  compare ρ σ τ s u t hs ht r p =
    chain (flip (Simulation.related ρ σ s t hs r)) (Simulation.related ρ τ u t ht p)

-- A self-reference with no roots is never demanded. It is still an
-- invalid implementation of a promise to erase that input.
module Dormant where
  open Code ⊤ (λ _ → atom ℕ)
  module P = Program ⊤ (λ _ → atom ℕ) (λ _ → atom ⊤) (λ _ → global tt)
                     (λ _ → ⊥) (tt ∷ []) (λ _ → here)
  module Check = P.Promise (λ _ → ⊥)

  eliminated : ¬ P.Graph.Need tt
  eliminated (_ , () , _)

  illegal : ¬ Check.Valid
  illegal = Check.excludes (Check.hidden-read tt tt refl id)
