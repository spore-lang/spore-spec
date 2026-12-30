{-# OPTIONS --safe --without-K #-}

-- A total conversion decision for checked programs returning observable
-- data. The expressions and all intermediate values may be higher-order.
open import Foundation
open import Data.Dickson using (Fin)
open import Inference.Program.Syntax
open import Inference.Program.Flow using (Table)

module Inference.Program.Decision {m : ℕ} (D : Language.Program (Fin m)) (direct : Table m) where

open Language (Fin m)
open import Data.WellFounded using (WF)
open import Inference.Program.Typing D direct
open import Inference.Program.Machine D
open import Inference.Program.Rank D
open Calls direct
open import Inference.Program.Readback (Fin m)
open import Inference.Program.Conversion D
open import Inference.Program.Fundamental D direct using (module Total; module Paired)
open import Inference.Program.Forwarding D using (Action; module Image)
import Inference.Program.Preservation D direct as Preservation
import Inference.Program.Demand D as W
import Inference.Program.Simulation D as S
import Inference.Unfolding as U

-- A closure may be in a field. In that case first eliminate the field
-- and apply it. Scalar conversion cannot decide function equality.
Ground : Ty → Set
Ground int = ⊤
Ground bool = ⊤
Ground unit = ⊤
Ground (list a) = Ground a
Ground (product a b) = Ground a × Ground b
Ground (sum a b) = Ground a × Ground b
Ground (tree _ _) = ⊥
Ground (_ ⇒ _) = ⊥

private
  Observable : Rel → Set
  Observable R = ∀ {x y} → R x y → Data x × (x ≡ y)

  cells : ∀ {R} → Observable R → Observable (Spine R)
  cells h empty′ = (_ , refl) , refl
  cells h (cell′ {x = x} {u = u} l r) with h l | cells h r
  ... | p , refl | q , refl = two item {x} {u} p q , refl

observe : ∀ a → Ground a → Observable (Related a)
observe int _ (scalar (pos _)) = (_ , refl) , refl
observe int _ (scalar (neg _)) = (_ , refl) , refl
observe bool _ (scalar true) = (_ , refl) , refl
observe bool _ (scalar false) = (_ , refl) , refl
observe unit _ trivial = (_ , refl) , refl
observe (list a) g h = cells (observe a g) h
observe (product a b) (g , k) (pair′ {x = x} {u = u} l r) with observe a g l | observe b k r
... | p , refl | q , refl = two tuple {x} {u} p q , refl
observe (sum a b) (g , _) (first′ {x = x} l) with observe a g l
... | p , refl = one-side left {x} p , refl
observe (sum a b) (_ , k) (second′ {x = x} r) with observe b k r
... | p , refl = one-side right {x} p , refl

start : Term → U.Body State
start t = U.call (run t [] ▷ [])

private
  at-job : Job → U.Body State
  at-job j = U.call (j ▷ [])

  equal-data : ∀ {a l r} → Ground a → Computes a l r → Def.Converts (at-job l) (at-job r)
  equal-data {a} g (yield _ _ p q h) with observe a g h
  ... | (_ , k) , refl = Def.common (forward (result′ (complete p) k))
                                   (forward (result′ (complete q) k)) refl

module Checked (defs : Definitions) (wf : WF Call) where
  open Total defs wf public

  related-inputs : ∀ {Γ t a ρ ξ} → Has miss Γ t a → Ground a → Envs base Γ ρ ξ →
    Def.Converts (U.call (run t ρ ▷ [])) (U.call (run t ξ ▷ []))
  related-inputs {a = a} h g e = equal-data {a} g (evaluate h e)

  -- Compare definitions via a checked redirection. Each application
  -- still pays for the original graph edge. No eta equation is added
  -- to conversion, even when a function occurs in a positive field.
  module Companion (π : Action) (ok : Image.Implements π) where
    open Image π using (term)
    module ImageTypes = Preservation π ok
    open ImageTypes public using () renaming (typed to preserves-typing)
    typed-body = ImageTypes.typed-body defs
    open Paired.Total π ok defs wf public renaming (evaluate to paired; definition to functions)

    -- Transport a complete run as well as its conversion class. This
    -- identifies the actual encoded value under a later substitution.
    same-result : ∀ {Γ t a ρ ξ v} → Has miss Γ t a → Ground a → Envs base Γ ρ ξ →
      (run t ρ ▷ []) ↝ (return v ▷ []) → (run (term t) ξ ▷ []) ↝ (return v ▷ [])
    same-result {t = t} {a} {ξ = ξ} h g e p with paired h e
    ... | yield x y l r rel = subst (λ v → (run (term t) ξ ▷ []) ↝ (return v ▷ []))
      (trans (sym (snd (observe a g rel))) (unique (complete l) p)) (complete r)

    compatible : ∀ {Γ t a ρ ξ} → Has miss Γ t a → Ground a → Envs base Γ ρ ξ →
      Def.Converts (at-job (run t ρ)) (at-job (run (term t) ξ))
    compatible {a = a} h g e = equal-data {a} g (paired h e)

    preserves : ∀ {Γ t u a ρ ξ} → Has miss Γ t a → Has miss Γ u a → Ground a → Envs base Γ ρ ξ →
      let from = Def.Converts (at-job (run t ρ)) (at-job (run u ρ))
          to = Def.Converts (at-job (run (term t) ξ)) (at-job (run (term u) ξ))
      in (from → to) × (to → from)
    preserves h k g e =
      let l = compatible h g e
          r = compatible k g e
      in (λ p → Def.chain (Def.reverse l) (Def.chain p r)) ,
         (λ p → Def.chain l (Def.chain p (Def.reverse r)))

    weak-head : ∀ {Γ t a ρ ξ θ φ} → Has miss Γ t a → Ground a → Envs base Γ ρ ξ →
      S.Aligned ρ θ → S.Aligned ξ φ →
      Σ Value λ v → W.Reads (W.run t θ) v × W.Reads (W.run (term t) φ) v
    weak-head {a = a} h g e l r with paired h e
    ... | yield x y p q z with observe a g z
    ...   | d , refl = x , S.demand (complete p) d l , S.demand (complete q) d r

  decide : ∀ {t u a} → Has miss [] t a → Has miss [] u a → Ground a →
    Dec (Def.Converts (start t) (start u))
  decide {a = a} h k g with closed h | closed k
  ... | yield _ _ p _ l | yield _ _ q _ r = Endpoints.decide (complete p) (complete q)
    (snd (fst (observe a g l))) (snd (fst (observe a g r)))
