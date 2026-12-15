{-# OPTIONS --safe --without-K #-}

module Erasure.Defer where

open import Foundation
open import Effects.Tree using (Signature; Tree; Rel; result; step)
open import Effects.Cleanup using (Routes; Address)
open import Effects.Protocol using (Policy; module Verify)
open import Erasure.Layout using (Layout; Full; compact; Expr; meaning; compile; simulate; Result; ok; invalid; Valid)
import Effects.Scoped as Scope
import Effects.Simulation as Sim
import Effects.Ownership as Stack
import Effects.Occurrences as Occurrences

-- Changing the saved payload is a homomorphism of stack segments. In
-- particular only the live spine, never a held continuation, is appended.
module Map {i j} {A : Set i} {B : Set j} (f : A → B) where
  module F = Stack A
  module G = Stack B

  stack : F.Stack → G.Stack
  stack F.end = G.end
  stack (x F.▷ s) = f x G.▷ stack s
  stack (F.boundary s) = G.boundary (stack s)
  stack (F.held p s) = G.held (stack p) (stack s)

  append : (p s : F.Stack) → stack (p F.∙ s) ≡ (stack p G.∙ stack s)
  append F.end s = refl
  append (x F.▷ p) s = cong (f x G.▷_) (append p s)
  append (F.boundary p) s = cong G.boundary (append p s)
  append (F.held t p) s = cong (G.held (stack t)) (append p s)

  move : ∀ {s t} → F.Move s t → G.Move (stack s) (stack t)
  move (F.suspend {p} {s}) rewrite append p s = G.suspend
  move (F.discard {p} {s}) rewrite append p s = G.discard
  move (F.resume {a} {p} {s})
    rewrite append a (F.held p s) | append p (a F.∙ s) | append a s =
    G.resume {arm = stack a} {p = stack p} {s = stack s}
  move F.enter = G.enter
  move F.exit = G.exit

  execution : ∀ {s rs ds t} → F.Execution s rs ds t →
              G.Execution (stack s) (map f rs) (map f ds) (stack t)
  execution F.halt = G.halt
  execution (F.move m e) = G.move (move m) (execution e)
  execution (F.register x e) = G.register (f x) (execution e)
  execution (F.start x e) = G.start (f x) (execution e)

module Deferred {S : Signature} (P : Policy S) where
  module V = Verify P
  open V using (Registration; Replay; finish; consult-at; perform)
  open V.Registration

  -- For each reached path, both directions use exactly the same
  -- dependent replies. The log includes nested provider consultations.
  forward : ∀ {ρ es a} {t : Tree S ⊤} {u : Tree S (Result ⊤)} →
            Rel Valid t u → Replay ρ t es a → Replay ρ u es (ok a)
  forward (result refl) (finish x) = finish (ok x)
  forward (step q h) (consult-at {p = p} cert run) =
    consult-at cert (forward (h _) run)

  reflect : ∀ {ρ es r} {t : Tree S ⊤} {u : Tree S (Result ⊤)} →
            Rel Valid t u → Replay ρ u es r → (ok tt ≡ r) × Replay ρ t es tt
  reflect (result refl) (finish _) = refl , finish tt
  reflect (step q h) (consult-at cert run) with reflect (h _) run
  ... | e , exec = e , consult-at cert exec

  record Stored : Set where
    constructor save
    field
      id-number : ℕ
      destination : Routes S
      code : Tree S (Result ⊤)
  open Stored

  -- The proof couples the source and target jobs. Only Stored passes to
  -- the target execution. In particular the full environment is absent.
  record Pair : Set where
    constructor checked-job
    field
      registration : Registration
      target : Tree S (Result ⊤)
      related : Rel Valid (action registration) target

    stored : Stored
    stored = save (ticket registration) (routes registration) target
  open Pair

  register : ∀ {i j} {Γ : Layout i j} (n : ℕ) (ρ : Routes S)
             (e : Expr Γ S ⊤) (γ : Full Γ) → V.Safe ρ (meaning e γ) → Pair
  register {Γ = Γ} n ρ e γ safe =
    checked-job (V.register n ρ (meaning e γ) safe) (compile e (compact Γ γ)) (simulate e γ)

  no-invalid : ∀ (p : Pair) es → ¬ Replay (destination (stored p)) (target p) es invalid
  no-invalid p es run with reflect (related p) run
  ... | () , _

  -- The implicit Unit result is discarded only after evaluating all
  -- requests. Invalid results cannot occur on a related computation.
  execute : Tree S (Result ⊤) → Tree S ⊤
  execute (Effects.Tree.done _) = Effects.Tree.done tt
  execute (Effects.Tree.ask q k) = Effects.Tree.ask q (λ r → execute (k r))

  agreement : ∀ {x y} → Rel Valid x y → Effects.Tree._≈_ x (execute y)
  agreement (result refl) = result refl
  agreement (step q h) = step q λ r → agreement (h r)

  defer-preserves : ∀ {i j k} {A : Set i} {B : Set j} {R : A → B → Set k} {O : Signature}
                    {x : Scope.Block O S A} {y : Scope.Block O S B} →
                    (p : Pair) → Sim.Sim R x y →
                    Sim.Sim R (Scope.defer (action (registration p)) x)
                                     (Scope.defer (execute (code (stored p))) y)
  defer-preserves p = Sim.defer-rel (agreement (related p))

  Event : Set
  Event = ℕ × List (Address S)

  data Log : List Stored → List Event → Set where
    empty : Log [] []
    started : ∀ {r rs es more} → Replay (destination r) (code r) es (ok tt) →
              Log rs more → Log (r ∷ rs) ((id-number r , es) ∷ more)

  replay : ∀ ds → Log (map stored ds) (map V.trace (map registration ds))
  replay [] = empty
  replay (x ∷ xs) =
    started (forward (related x) (perform (checked (registration x)))) (replay xs)

  module Linked = Stack Pair
  module Thin = Stack Stored
  module ThinJobs = Occurrences Stored
  module Source = Map registration
  module Target = Map stored

  -- Includes early discard, delayed discard, resumption and a new
  -- discard of a previously resumed segment. No normal result is needed.
  record Simulation (s t : Linked.Stack) (rs ds : List Pair) : Set where
    field
      full : V.Machine.Execution (Source.stack s) (map registration rs)
               (map registration ds) (Source.stack t)
      compacted : Thin.Execution (Target.stack s) (map stored rs) (map stored ds) (Target.stack t)
      source-log : V.Log (map registration ds) (map V.trace (map registration ds))
      target-log : Log (map stored ds) (map V.trace (map registration ds))
      linear : (ThinJobs.pending (Target.stack s) ThinJobs.∪ ThinJobs.entries (map stored rs))
              ThinJobs.≅ (ThinJobs.pending (Target.stack t) ThinJobs.∪ ThinJobs.entries (map stored ds))

  preserves : ∀ {s t rs ds} → Linked.Execution s rs ds t → Simulation s t rs ds
  preserves {ds = ds} h = record
    { full = Source.execution h
    ; compacted = Target.execution h
    ; source-log = V.executed (map registration ds)
    ; target-log = replay ds
    ; linear = ThinJobs.account (Target.execution h)
    }
