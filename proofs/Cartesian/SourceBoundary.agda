{-# OPTIONS --safe --without-K --two-level #-}

-- A dependent Spore family B(x) over a dimension expression.
-- The fixed heads need only give terms of B(v) for the declared
-- vertex v. No extension to a section of B is required.
module Cartesian.SourceBoundary where

open import Foundation hiding (cast)
open import Agda.Primitive using (SSetω)
open import Purity.Lattice using (pure)
open import Task.Tree using (Signature; Command)
open import Cartesian.Faces using (Dim; Face; _+ᵈ_; join; const; Holds; merge; project; _·_)
open import Cartesian.SideTerms using (Symbols; module Syntax)
open import Cartesian.SideSyntax using (module Source)
open import Cartesian.ObserverSyntax using (module Language)
open import Cartesian.BoundaryTerms using (Heads; module Terms)
import Cartesian.Cover as DNF
import Cartesian.Clauses as Clauses
import Cartesian.BoundaryRules as RulesOf
import Cartesian.BoundaryModel as Semantics
import Cartesian.Extension as Extension
import Cartesian.Checking as Checking
import Cartesian.CanonicalExtension as Canonical
import Cartesian.SideInterpretation as I
import Cartesian.ObserverModel as Sem
open import Cartesian.Decision using (Decide)
open import Cartesian.Paired using (left; L)
open import Cartesian.OpenProducts using (module Scope)
import Cartesian.Pointed as P
open import Cartesian.PointedGlue using (Univalence)
open import Cartesian.Container using (IsSet)
open import PathRules using (Rules)

module SyntaxOf (S : Signature) {K T level g} {Γ : Language.Ctx S g}
    (D : Source.Scope S K level Γ) (H : Heads K T) where
  open Language S hiding (Γ; B; Δ; i; app; call)
  open Source.In S K level D using (Expr; normal; type; value)
  open Heads H
  private
    variable
      X : Set

  record Family (i : Level) : SSetω where
    field
      returns : Ty (Γ ▻ type T) i
      vary : Dependent → Tm Γ pure (Arr pure (type T) returns)
      fixed : (f : Fixed) → Tm Γ pure (maps (type (input f)) (returns [ single (value (index f)) ]))

  module In {i} (B₀ : Family i) where
    open Family B₀
    module E = Terms H
    data Raw (X : Set) : SSetω where
      app : (f : Dependent) (t : Tm Γ pure (Arr pure (type T) returns)) →
            t ≃ vary f → Expr X T → Raw X
      local : (f : Fixed) (t : Tm Γ pure (maps (type (input f)) (returns [ single (value (index f)) ]))) →
              t ≃ fixed f → Expr X (input f) → Raw X

    reduce : Raw X → E.Expr X
    reduce (app f _ _ x) = inl f , normal x
    reduce (local f _ _ x) = inr f , normal x

    module Block (I Δ : Set) where
      module R = RulesOf.Source H I Δ
      data Walls : Face I → SSetω where
        empty : Walls (const false)
        on : ∀ {φ} → Raw (I +ᵈ Δ) → Walls φ
        add : ∀ {φ ψ} → Walls φ → Walls ψ → Walls (join φ ψ)

      compile-walls : ∀ {φ} → Walls φ → R.Rows φ
      compile-walls empty = R.empty
      compile-walls (on t) = R.entry (reduce t)
      compile-walls (add w v) = R.more (compile-walls w) (compile-walls v)

      module CheckAt (a : Expr (I +ᵈ Δ) T) = R.AtType (normal a)

      -- The same surface expression may elaborate differently under
      -- different expected fibres. Keep every elaborated term in order.
      module Expand (di : Decide I) where
        module C = DNF I di
        module F = Clauses di
        data Bodies : C.Cover → SSetω where
          done : Bodies []
          next : ∀ {c cs} → Raw (I +ᵈ Δ) → Bodies cs → Bodies (c ∷ cs)

        data CheckedRhs : C.Cover → SSetω where
          -- Even an impossible guard must have a scoped pure RHS.
          unreachable : Raw (I +ᵈ Δ) → CheckedRhs []
          first : ∀ {c cs} → Raw (I +ᵈ Δ) → Bodies cs → CheckedRhs (c ∷ cs)

        rows : ∀ {cs} → Bodies cs → Walls (F.formula cs)
        rows done = empty
        rows (next b bs) = add (on b) (rows bs)

        emit : ∀ {cs} → CheckedRhs cs → Walls (F.formula cs)
        emit (unreachable _) = empty
        emit (first b bs) = add (on b) (rows bs)

        module Branch (φ : Face I) where
          Rhs = CheckedRhs (F.clauses φ)
          lower : Rhs → Walls (F.formula (F.clauses φ))
          lower = emit

          -- Specialize the expected fibre at this clause, keeping
          -- every name not mentioned by the clause free.
          context : ∀ {c} → At c (F.clauses φ) → Holds φ (C.point c)
          context {c} k = F.recover φ (c , k , F.live φ k)

    module Model (M : Rules) (s : IsSet (Command S)) (J : Set) {V} (dv : Decide V)
        (u : ∀ {k} → Univalence k) (γ : P.El (left (Sem.For.Env M S s J V u Γ))) (α : J) where
      module C = I.For.Coefficients M S s J V u D γ
        using (TmType; eval; convert-term; direct; preserves; module R)
      open Sem.For M S s J V u using (Env; ty)
      module N = Syntax K using (Normal)
      B = Scope.Over.at-env (left (Env Γ)) (L (ty (type T))) (L (ty returns)) γ

      Fibre : C.R.Local T α → Set i
      Fibre (x , a) = Σ (fst B x) λ y → fst (snd B α x a y)
      Result : N.Normal V T → Set i
      Result n = Fibre (C.R.render α n)

      call : P.El (C.TmType (Arr pure (type T) returns)) → ∀ x → Fibre x
      call f (x , a) = fst f x , snd f α x a
      apply-at : ∀ f → P.El (C.TmType (maps (type (input f)) (returns [ single (value (index f)) ]))) →
        C.R.Local (input f) α → Result (Syntax.atom (index f))
      apply-at f t (x , a) = fst t x , snd t α x a

      read : (e : E.Expr V) → Result (E.tag e)
      read (inl f , n) = call (C.eval (vary f)) (C.R.render α n)
      read (inr f , n) = apply-at f (C.eval (fixed f)) (C.R.render α n)

      module Interpret = Semantics.Over H dv Result read

      -- Independent interpretation before reducing the ordinary
      -- function and its dimension argument. Its result lives over
      -- the still unreduced argument.
      raw-index : ∀ {X} → Raw X → (X → Dim V) → C.R.Local T α
      raw-index (app f t e x) σ = C.direct x α σ
      raw-index (local f _ _ _) σ = C.R.render α (Syntax.atom (index f))

      direct : ∀ {X} (t : Raw X) σ → Fibre (raw-index t σ)
      direct (app f t e x) σ = call (C.eval t) (C.direct x α σ)
      direct (local f t e x) σ = apply-at f (C.eval t) (C.direct x α σ)

      specializes : ∀ {X} (t : Raw X) σ →
        raw-index t σ ≡ C.R.render α (E.tag (E.replace σ (reduce t)))
      specializes (app _ _ _ x) σ = C.preserves x α σ
      specializes (local _ _ _ _) σ = refl

      private
        dependent : ∀ {f g x y} → f ≡ g → (p : x ≡ y) →
          subst Fibre p (call f x) ≡ call g y
        dependent refl refl = refl

      sound : ∀ {X} (t : Raw X) σ →
        subst Fibre (specializes t σ) (direct t σ) ≡ read (E.replace σ (reduce t))
      sound (app _ _ e x) σ = dependent (C.convert-term e) (C.preserves x α σ)
      sound (local f _ e x) σ = cong₂ (apply-at f) (C.convert-term e) (C.preserves x α σ)

      -- The two changes of fibre are different. The first comes
      -- from reducing the argument, the second from matching the
      -- expected type on this face. Neither is an equality reflection.
      on-face : ∀ {X n} (t : Raw X) σ (p : E.tag (E.replace σ (reduce t)) ≡ n) →
        subst Fibre (trans (specializes t σ) (cong (C.R.render α) p)) (direct t σ)
        ≡ Interpret.into (E.replace σ (reduce t)) p
      on-face t σ refl = trans (cong (λ h → subst Fibre h (direct t σ)) (unit (specializes t σ)))
        (sound t σ)
        where
          unit : ∀ {x y : C.R.Local T α} (p : x ≡ y) → trans p refl ≡ p
          unit refl = refl

      module AtType {I Δ} (a : Expr (I +ᵈ Δ) T) where
        open Block I Δ
        open CheckAt a using (Well; Introduces; module Checked)
        private
          Xs = I +ᵈ Δ
          family : Extension.Family Δ I V i
          family ρ σ = Result (Syntax.sub K (merge σ ρ) (normal a))

          evaluate : ∀ (t : Raw Xs) ρ σ →
            E.tag (E.replace (merge σ ρ) (reduce t)) ≡ Syntax.sub K (merge σ ρ) (normal a) → family ρ σ
          evaluate t ρ σ p = subst Fibre (trans (specializes t (merge σ ρ)) (cong (C.R.render α) p))
            (direct t (merge σ ρ))

        -- Evaluate the original branch selected by the face proof.
        clause : ∀ {φ} (w : Walls φ) ρ σ (h : Holds φ σ) →
          E.tag (E.replace (merge σ ρ) (R.side (compile-walls w) σ h)) ≡ Syntax.sub K (merge σ ρ) (normal a) →
          family ρ σ
        clause empty _ _ ()
        clause (on t) ρ σ _ = evaluate t ρ σ
        clause (add w v) ρ σ (inl h) = clause w ρ σ h
        clause (add w v) ρ σ (inr h) = clause v ρ σ h

        preserves : ∀ {φ} (w : Walls φ) ρ σ (h : Holds φ σ) p →
          clause w ρ σ h p ≡ Interpret.into (E.replace (merge σ ρ) (R.side (compile-walls w) σ h)) p
        preserves empty _ _ ()
        preserves (on t) ρ σ h p = on-face t (merge σ ρ) p
        preserves (add w v) ρ σ (inl h) p = preserves w ρ σ h p
        preserves (add w v) ρ σ (inr h) p = preserves v ρ σ h p

        module Given {φ} (w : Walls φ) (ok : Well (compile-walls w)) where
          module Check = Checked (compile-walls w) ok using (typed)
          module Ext = Interpret.Block (normal a) (compile-walls w) ok
            using (walls; coherent; module Intro; module Evaluate)
          term = λ ρ σ h → clause w ρ σ h (Check.typed ρ σ h)

          compatible : ∀ ρ σ p q → term ρ σ p ≡ term ρ σ q
          compatible ρ σ p q = trans (preserves w ρ σ p (Check.typed ρ σ p))
            (trans (Ext.coherent tt tt ρ σ p q) (sym (preserves w ρ σ q (Check.typed ρ σ q))))

          module Apply {L} (lookup : L → Extension.Ext Ext.walls) where
            open Ext.Evaluate L lookup public using (Cube; variable₀; lam; eta; alias; module Project)
              renaming (sound to preserves-form; reduce to whnf; β to β-normal; boundary to face)
            module Full = Canonical.For M H dv Result read (normal a) (compile-walls w) ok lookup
            open Full public using (canonical; converts; η; δ; open-shape)
            reduction : ∀ p ρ σ → whnf p ρ σ ≡ Extension.apply (canonical p) ρ σ
            reduction p ρ σ = trans (preserves-form p ρ σ) (sym (Full.computes p ρ σ))

            computes : ∀ p ρ σ h → whnf p ρ σ ≡ term ρ σ h
            computes p ρ σ h = trans (face p ρ σ h) (sym (preserves w ρ σ h (Check.typed ρ σ h)))

            module Lambda (b : Raw Xs) (good : Introduces (compile-walls w) (reduce b)) where
              private
                module All = Checked (R.more (R.entry {φ = const true} (reduce b)) (compile-walls w))
                  good using (typed)
              body = λ ρ σ → evaluate b ρ σ (All.typed ρ σ (inl tt))
              β : ∀ ρ σ → whnf (lam (reduce b) good) ρ σ ≡ body ρ σ
              β ρ σ = trans (β-normal (reduce b) good ρ σ)
                (sym (on-face b (merge σ ρ) (All.typed ρ σ (inl tt))))

        module OnGuard (di : Decide I) (φ : Face I) where
          open Expand di using (module F; module Branch)
          open Branch φ using (Rhs; lower)

          module CheckedBranch (b : Rhs) (ok : Well (compile-walls (lower b))) where
            module BlockOf = Given (lower b) ok
            module Apply {L} (lookup : L → Extension.Ext BlockOf.Ext.walls) where
              open BlockOf.Apply lookup public
              -- Start with the declared guard, before splitting
              -- clauses, and finish at one of its typed RHSs.
              active : ∀ p ρ σ → (h : Holds φ σ) →
                whnf p ρ σ ≡ BlockOf.term ρ σ (F.expand φ h)
              active p ρ σ h = computes p ρ σ (F.expand φ h)
              -- Even a later surviving clause computes the same value.
              clause-at : ∀ {c} p ρ σ (k : At c (F.clauses φ)) (h : DNF.Fits I di c σ) →
                whnf p ρ σ ≡ BlockOf.term ρ σ (F.select (F.clauses φ) k h)
              clause-at p ρ σ k h = computes p ρ σ (F.select (F.clauses φ) k h)
              absent : ∀ {σ : I → Dim V} → ¬ Holds φ σ → ¬ Holds (F.formula (F.clauses φ)) σ
              absent n p = n (F.contract φ p)

      -- Project the formal prefix before supplying actual arguments.
      -- This also covers a disjunct whose different clauses required
      -- different elaborations of the RHS.
      module Prefix {I X Δ} (di : Decide (I +ᵈ X)) (φ : Face (I +ᵈ X))
          (θ : I → Dim Δ) (a : Expr ((I +ᵈ X) +ᵈ Δ) T) where
        open Block (I +ᵈ X) Δ
        open CheckAt a using (Well)
        open Expand di using (module F; module Branch)
        open Branch φ using (Rhs; lower)
        module Guard = AtType.OnGuard a di φ
        module Input (b : Rhs) (ok : Well (compile-walls (lower b))) where
          module Original = Guard.CheckedBranch b ok
          module Partial = Extension.Prefix θ Original.BlockOf.Ext.walls
          shape = Extension.face Partial.projected tt

          -- The two shapes agree in every world, even if the
          -- supplied prefix is an endpoint or repeats a name.
          retain : ∀ {W} (σ : X → Dim W) → Holds (project φ) σ → Holds shape σ
          retain σ h = Cartesian.Faces.generalize (F.formula (F.clauses φ)) σ
            (F.expand φ (Checking.fresh φ σ h))

          reflect : ∀ {W} (σ : X → Dim W) → Holds shape σ → Holds (project φ) σ
          reflect σ h = Cartesian.Faces.generalize φ σ (F.contract φ
            (Checking.fresh (F.formula (F.clauses φ)) σ h))

          module Save {L} (lookup : L → Extension.Ext Original.BlockOf.Ext.walls) where
            open Original.Apply lookup using (Cube; canonical; whnf; active; reduction)
            line : Cube → Extension.Ext Partial.projected
            line p = Partial.partial (canonical p)

            grouped : ∀ p ρ σ → Extension.apply (line p) ρ σ ≡ whnf p ρ (merge (ρ · θ) σ)
            grouped p ρ σ = trans (Partial.grouped (canonical p) ρ σ) (sym (reduction p ρ _))

            -- No premise about shape. The original guard suffices.
            original : ∀ p ρ σ (h : Holds φ (merge (ρ · θ) σ)) →
              Extension.apply (line p) ρ σ ≡ Original.BlockOf.term ρ (merge (ρ · θ) σ) (F.expand φ h)
            original p ρ σ h = trans (grouped p ρ σ) (active p ρ _ h)
