{-# OPTIONS --safe --without-K --two-level #-}

-- Connect the output of the finite source check to both the pure
-- kernel and the existing Cartesian boundary and projection semantics.
open import Foundation hiding (cast; At)
open import Cartesian.Decision using (Decide)
open import Cartesian.ImplicitLists using (Binding; Rhs; other; list; brackets; omitted; explicit;
  Spine; stop; step; module For)

module Cartesian.ListBoundary {Name A P : Set} (lookup : Name → Binding)
    (da : Decide A) (dp : Decide P) (endpoint : P → Bool → A ⊎ A) where

import Syntax as K
import Model as Core
import Cartesian.ListCall as Call
import Cartesian.ListClauses as Generate
import Cartesian.Clauses as Clauses
import Cartesian.SourceBoundary as Source
import Cartesian.Extension as Ext
import Cartesian.ObserverModel as Sem
import Cartesian.Pointed as Points
open import Cartesian.SideSyntax using (module Source)
open import Cartesian.ObserverSyntax using (line; module Language)
open import Cartesian.Faces using (Face; Dim; Holds; merge; bound; _+ᵈ_; _·_)
open import Cartesian.Paired using (left)
open import Cartesian.PointedGlue using (Univalence)
open import Cartesian.Container using (IsSet)
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules)
open import Purity.Lattice using (pure)

open For lookup da dp endpoint using (Expected; symbols; heads; sub; argument) renaming (atom to vertex)
module Lists = Generate lookup da dp endpoint

module Block {I Δ} (di : Decide I) (a : Expected (I +ᵈ Δ)) (e : Rhs Name A) (φ : Face I) where
  module Check = Lists.Check di a e
  open Check.Run φ public

  -- The program only supplies a successful test, never a manually
  -- typed body or a compatibility proof for any individual clause.
  module Success (ok : Pass result) where
    checked = accept result ok
    ds = fst checked
    rows = Check.emit cs ds
    canonical = Check.canonical cs ds
    well = Check.well canonical
    open Check.Given φ ds public using (derive; consistent; rerun) renaming (stable to stable-derivation)

    module Kernel {g i} {Γ : K.Ctx g} (types : A → K.Ty Γ i) where
      typed : ∀ {V} (α : Check.Xs → Dim V) (h : Holds φ (α ∘ bound)) →
        K.Tm Γ (K.List (types (fst (derive α h))))
      typed α h = Call.term e _

      stable : ∀ {V W} (α : Check.Xs → Dim V) (β : V → Dim W) h k (γ : Core.Env Γ) →
        subst (λ t → List (Core.interpret (types t) γ)) (consistent α β h k)
          (Core.sound (typed α h) γ) ≡ Core.sound (typed (β · α) k) γ
      stable α β h k γ = Call.agree types γ e e (consistent α β h k)


-- Closed element types are represented by their actual pure carriers.
-- In particular there is no equality test on the interpreted types.
module Observer (S : Signature) (carrier : A → Set) where
  open Language S hiding (Γ; A; B; p; i; g; d; t; q)
  underlying : A ⊎ A → Set
  underlying (other a) = carrier a
  underlying (list a) = List (carrier a)

  label : ∀ {g} {Γ : Ctx g} → A ⊎ A → Tm Γ pure (U lzero)
  label a = code (atom (underlying a))

  module Context {g} {Γ : Ctx g}
      (paths₀ : (p : P) → Tm Γ pure (Eq line (label (endpoint p false)) (label (endpoint p true)))) where
    module Index = Cartesian.SideSyntax.Source S symbols (λ _ → lsuc lzero)
    D : Index.Scope Γ
    Index.Scope.type D _ = U lzero
    Index.Scope.value D = label
    Index.Scope.path D = paths₀
    Index.Scope.op D ()

    module B = Source.SyntaxOf S D heads
    F : B.Family lzero
    B.Family.returns F = El (cast U-sub top)
    B.Family.vary F ()
    B.Family.fixed F a = lam (cast (inverse (then (sub-cong (decode-at _) drop) atom-sub))
      (literal []))

    open B.In F using (Raw; local; reduce; module E)
    open Index.In D using (leaf; at-path; Expr)
    open Index.In D public using (normal)
    at-index : ∀ {X} → P → Dim X → Expr X tt
    at-index p = at-path p (paths₀ p) identical
    fixed = B.Family.fixed F

    -- The literal and a call normalize to the same specialization.
    -- The call retains the transparent definition until conversion.
    raw : ∀ {X} → Rhs Name A → A → Raw X
    raw brackets a = local a (fixed a) identical (leaf (other a) (label _) identical)
    raw (omitted _) a = local a (defined (fixed a)) (unfold _) (leaf (other a) (label _) identical)
    raw (explicit _ _) a = local a (defined (fixed a)) (unfold _) (leaf (other a) (label _) identical)

    residual : ∀ {X} (e : Rhs Name A) a → reduce (raw {X} e a) ≡ (inr a , vertex (other a))
    residual brackets a = refl
    residual (omitted _) a = refl
    residual (explicit _ _) a = refl

    -- Populate the original source interface from the decision.
    -- Compiling it produces exactly the rows used by the model.
    module Build {I Δ} (di : Decide I) (n : Expected (I +ᵈ Δ)) (e : Rhs Name A) where
      module T = Lists.Check di n e
      open B.In.Block F I Δ using (compile-walls; module Expand)
      open Expand di using (Bodies; done; next; CheckedRhs; unreachable; first; rows; emit)

      private
        bodies : ∀ {cs} → ⦃ _ : Spine cs ⦄ → T.Each cs → Bodies cs
        bodies ⦃ stop ⦄ _ = done
        bodies ⦃ step ⦃ s ⦄ ⦄ (d , ds) = next (raw e (fst d)) (bodies ⦃ s ⦄ ds)

        compiled : ∀ {cs} → ⦃ s : Spine cs ⦄ → (ds : T.Each cs) →
          compile-walls (rows (bodies ⦃ s ⦄ ds)) ≡ T.emit cs ds
        compiled ⦃ stop ⦄ _ = refl
        compiled ⦃ step ⦃ s ⦄ ⦄ (d , ds) =
          cong₂ T.R.more (cong T.R.entry (residual e (fst d))) (compiled ⦃ s ⦄ ds)

      generate : ∀ {cs} → ⦃ _ : Spine cs ⦄ → T.Accepted cs → CheckedRhs cs
      generate ⦃ stop ⦄ (_ , dead) = unreachable (raw e (argument e {n = n} (dead refl)))
      generate ⦃ step ⦃ s ⦄ ⦄ ((d , ds) , _) = first (raw e (fst d)) (bodies ⦃ s ⦄ ds)

      exact : ∀ {cs} → ⦃ s : Spine cs ⦄ → (r : T.Accepted cs) →
        compile-walls (emit (generate ⦃ s ⦄ r)) ≡ T.emit cs (fst r)
      exact ⦃ stop ⦄ _ = refl
      exact ⦃ step ⦃ s ⦄ ⦄ ((d , ds) , _) = compiled ⦃ step ⦃ s ⦄ ⦄ (d , ds)

    module Run {I Δ} (di : Decide I) (n : Expected (I +ᵈ Δ)) (e : Rhs Name A) (φ : Face I)
        (ok : let open Block di n e φ in Pass result)
        (M : Rules) (s : IsSet (Command S)) (J : Set) {V} (dv : Decide V)
        (u : ∀ {i} → Univalence i) (γ : Points.El (left (Sem.For.Env M S s J V u Γ))) (α : J) where
      module T = Lists.Check di n e
      open Block.Success di n e φ ok using (rows; well; ds; derive; module Kernel)
      open Clauses di using (clauses; expand)
      module Pure = Kernel {Γ = K.ε} (λ a → K.payload (carrier a))
      module R = T.R.AtType.Checked n rows well using (typed)
      module Eval = B.In.Model F M s J dv u γ α
        using (Result; read; direct; raw-index; specializes; on-face; Fibre; module Interpret; module C)
      module Walls = Eval.Interpret.Block n rows well using (walls; clause; module Evaluate)

      -- Reconstruct the typed source at the selected argument. The
      -- input can be any proof of the original, unsplit guard.
      module At (δ : T.Xs → Dim V) (h : Holds φ (δ ∘ bound)) where
        d = derive δ h
        arg = fst d
        rhs = raw {T.Xs} e arg
        index = snd (snd d)
        row = E.replace δ (T.row arg)
        actual = E.replace δ (reduce rhs)
        normalize : actual ≡ row
        normalize = cong (E.replace δ) (residual e arg)
        matches = trans (cong E.tag normalize) index
        value = Eval.Interpret.into row index

        -- The same transport is used for the result of the original
        -- transparent application and for the selected residual row.
        source : subst Eval.Fibre
          (trans (Eval.specializes rhs δ) (cong (Eval.C.R.render α) matches))
          (Eval.direct rhs δ) ≡ value
        source = trans (Eval.on-face rhs δ matches) (Eval.Interpret.same normalize matches index)

        private
          cancel-transport : ∀ {x y} (p : x ≡ y) (v : Eval.Result x) →
            subst Eval.Result (sym p) (subst Eval.Result p v) ≡ v
          cancel-transport refl _ = refl

        -- Recover the list by the exact index equality of this
        -- derivation. No choice of a path between list values.
        observe : Eval.Result (sub δ n) → List (carrier arg)
        observe v = fst (subst Eval.Result (sym index) v)

        pure-result : observe value ≡ Core.sound (Pure.typed δ h) tt
        pure-result = trans (cong fst (cancel-transport index (Eval.read row)))
          (sym (cong (λ f → f tt) (Call.computes e (K.payload (carrier arg)))))

      module Apply {L} (env : L → Ext.Ext Walls.walls) where
        open Walls.Evaluate L env public using (Cube; alias; lam; variable₀)
          renaming (reduce to whnf)
        computes : ∀ p ρ σ (h : Holds φ σ) →
          whnf p ρ σ ≡ At.value (merge σ ρ) h
        computes p ρ σ h = trans (Walls.Evaluate.boundary L env p ρ σ (expand φ h))
          (Eval.Interpret.same (cong (E.replace δ) (T.selected (clauses φ) ds δ (expand φ h)))
            (R.typed ρ σ (expand φ h)) (At.index δ h))
          where δ = merge σ ρ

        kernel : ∀ p ρ σ (h : Holds φ σ) →
          At.observe (merge σ ρ) h (whnf p ρ σ) ≡ Core.sound (Pure.typed (merge σ ρ) h) tt
        kernel p ρ σ h = trans (cong (At.observe (merge σ ρ) h) (computes p ρ σ h))
          (At.pure-result (merge σ ρ) h)
