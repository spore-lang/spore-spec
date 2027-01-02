{-# OPTIONS --safe --without-K --two-level #-}

-- Several recursive transfers and elimination of returned constructors
-- use the same ordered source proof and kernel assignment as one call.
open import Foundation
open import Data.Dickson using (Fin)
open import Evidence.Decision using (Choice)
open import Inference.Program.Syntax
open import Inference.Program.Flow using (Table)
open import Cartesian.ProgramData
import Inference.Program.Arms as Arms
import Inference.Program.CallTrace as History
import Inference.Program.Branch as B
import Inference.Program.BranchInvocation as Invocation
import Inference.Program.BranchSoundness as Sound
import Inference.Program.Operands as O
import Inference.Program.Transfers as T
import Inference.Program.OperandSoundness as Types
open import Cartesian.ProgramInputs using (Supply)
import Cartesian.ProgramFields as Fields
import Inference.Program.Replay as R
import Inference.Program.Transparency as Visibility
import Inference.Program.Returns as Returns
import Model as M
import Syntax as K

module Cartesian.ProgramTree {m : ℕ} (D : Language.Program (Fin m))
    (direct : Table m) (q : R.Query m)
    (caller′ : Supply D (R.Query.types q)) ⦃ A : Layout (R.Query.carrier q) ⦄
    {plan : Returns.Shape (Fin m) (R.Query.witness q)} {boundary : Visibility.Access D}
    (declaration : Arms.For.Client.Checked D direct q plan boundary)
    (s : O.Signature) (mode : B.Mode) (formed : T.Header.Formed s) where

open Language (Fin m)
open R.Query q hiding (ρ)
open Values {m} (Supply.scope caller′) using (encode)
open import Inference.Program.Machine D using (unique; complete)
open import Inference.Program.Rank D using (Envs; base)
open Arms.For.Client.Checked declaration using (module Sites; local-conversions)
private
  module Terms = Fields D direct q caller′ Sites.typed
  module H = History D q plan
  module R′ = Invocation D q plan s mode formed
  open Terms using (Input; Output; inputs; eligible)
module Ordered = Terms.Whole (Sites.Sound.universal local-conversions)

-- The tree index remains the very one computed by the ordered data
-- program. No value of the family is used to guess an index.
Execution = ∀ {ρ ξ} → Envs base Γ ρ ξ → Σ Value λ v → H.Tree s mode right-end v ρ

module Verified (execute : Execution) where
  module Given {ρ ξ} (h : Envs base Γ ρ ξ) where
    output-index = fst (execute h)
    history = snd (execute h)
    open R′.Applied history public

    agrees : ∀ {v} → Terms.RunsIn left-end ρ v → output-index ≡ v
    agrees = unique (complete (H.endpoint history))

  module Sample {ρ ξ} (h : Envs base Γ ρ ξ) = Given h using (output-index; events; actual)

  module AtCaller {g} {Ω : K.Ctx g} (σ : K.Sub Ω Ordered.Δ) (η : M.Env Ω) where
    private module N = Ordered.Natural σ η
    open Given (eligible N.γ) public
    expected-index = M.sound (K._⟨_⟩ Ordered.lhs σ) η

    aligned : output-index ≡ encode A N.γ expected-index
    aligned = agrees (fst N.commutes)

    module Later (τ : ℕ → Value) where
      replayed = H.Later.replay-tree τ history

      module Substituted {ℓ k} {X : Set ℓ} (d : X) (P : ℕ → List X → X → Set k)
          {xs : List X} {ops : O.Algebra X}
          (p : Types.AtIndex.Input d P s O.unchanged xs ops) =
        With.Under d P p τ replayed

  module Kernel (X : Input → Set) (d : ∀ γ → X γ)
      (P : (γ : Input) → Output γ → ℕ → List (X γ) → X γ → Set)
      (xs : ∀ γ → List (X γ)) (f : ∀ γ → O.Algebra (X γ))
      (valid : ∀ γ → Types.AtIndex.Input (d γ) (P γ (M.sound Ordered.lhs (tt , γ))) s
        O.unchanged (xs γ) (f γ)) where
    private
      module App (γ : Input) = AtCaller.With K.ident (tt , γ) (d γ)
        (P γ (M.sound Ordered.lhs (tt , γ))) (valid γ)

      returns : (γ : Input) → Choice (X γ) → Set
      returns γ = Sound.Answer mode (P γ (M.sound Ordered.lhs (tt , γ)) (O.count s) (App.inferred γ))

    open Ordered.Returned (Choice ∘ X) returns App.read-term App.value App.from-source App.preserves App.computes public
