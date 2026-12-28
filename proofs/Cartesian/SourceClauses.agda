{-# OPTIONS --safe --without-K --two-level #-}

-- One resolved source expression per face. Specialize it at every
-- surviving clause and compare the resulting rows to the original
-- syntax in both directions, including at arbitrary later probes.
module Cartesian.SourceClauses where

open import Foundation
open import Task.Tree using (Signature; Command)
open import Cartesian.Faces using (Dim; end; var; act-dim; Face; join; const; Holds;
  _+ᵈ_; bound; free; merge; _·_)
open import Cartesian.Decision using (Decide)
open import Cartesian.SideTerms using (Symbols; module Syntax)
open import Cartesian.SideSyntax using (module Source)
open import Cartesian.ObserverSyntax using (module Language)
open import Cartesian.BoundaryTerms using (Heads)
import Cartesian.SourceBoundary as B
import Cartesian.Extension as Extension
import Cartesian.RefineExtension as Refinement
import Cartesian.ObserverModel as Sem
import Cartesian.Pointed as P
open import Cartesian.Paired using (left)
open import Cartesian.PointedGlue using (Univalence)
open import Cartesian.Container using (IsSet)
open import PathRules using (Rules)

module For (S : Signature) {K T level g} {Γ : Language.Ctx S g}
    (D : Source.Scope S K level Γ) (H : Heads K T) {i} (family : B.SyntaxOf.Family S D H i)
    (I Δ : Set) (di : Decide I) where
  open B.SyntaxOf.In S D H family using (Raw; app; local; reduce; module E)
  open B.SyntaxOf.In.Block S D H family I Δ
    using (Walls; empty; on; add; compile-walls; module CheckAt; module R; module Expand)
  open R using (Xs; side; Refines; combine)
  open Expand di using (module F; module C)
  open Source.In S K level D using (Expr; normal; beta)
  open Syntax K using (resp)
  private
    variable
      φ : Face I
      V : Set

  -- Preserve all ambient variables and all unbound formal ones.
  restrict : C.Clause → Xs → Dim Xs
  restrict c (free z) = var (free z)
  restrict c (bound x) = act-dim (var ∘ bound) (C.point c x)

  at-clause : C.Clause → Raw Xs → Raw Xs
  at-clause c (app f t e x) = app f t e (beta x (restrict c))
  at-clause c (local f t e x) = local f t e (beta x (restrict c))

  private
    specializes : ∀ c t → reduce (at-clause c t) ≡ E.replace (restrict c) (reduce t)
    specializes c (app _ _ _ _) = refl
    specializes c (local _ _ _ _) = refl

    factor : ∀ (c : C.Clause) (ρ : Δ → Dim V) σ → C.Fits c σ →
      ∀ z → (merge σ ρ · restrict c) z ≡ merge σ ρ z
    factor c ρ σ h (free _) = refl
    factor c ρ σ h (bound x) = trans (formal (C.point c x)) (C.factor c h x)
      where
        formal : (r : Dim I) → act-dim (merge σ ρ) (act-dim (var ∘ bound) r) ≡ act-dim σ r
        formal (end _) = refl
        formal (var _) = refl

    instances : Raw Xs → (cs : C.Cover) → R.Rows (F.formula cs)
    instances t [] = R.empty
    instances t (c ∷ cs) = R.more (R.entry (reduce (at-clause c t))) (instances t cs)

    -- Every branch, including a later one on a shared face,
    -- residualizes to the source expression at the actual probe.
    agree : ∀ (t : Raw Xs) (cs : C.Cover) (ρ : Δ → Dim V) σ h →
      E.replace (merge σ ρ) (side (instances t cs) σ h) ≡
      E.replace (merge σ ρ) (reduce t)
    agree t [] ρ σ ()
    agree t (c ∷ cs) ρ σ (inr h) = agree t cs ρ σ h
    agree t (c ∷ cs) ρ σ (inl h) =
      trans (cong (E.replace δ) (specializes c t)) (trans (E.compose δ (restrict c) (reduce t))
        (cong (fst (reduce t) ,_) (resp (factor c ρ σ (F.parse c h)) (snd (reduce t)))))
      where δ = merge σ ρ

  shape : Walls φ → Face I
  shape empty = const false
  shape (on {φ} t) = F.formula (F.clauses φ)
  shape (add v w) = join (shape v) (shape w)

  split : (w : Walls φ) → R.Rows (shape w)
  split empty = R.empty
  split (on {φ} t) = instances t (F.clauses φ)
  split (add v w) = R.more (split v) (split w)

  expand : (w : Walls φ) → Refines (compile-walls w) (split w)
  expand empty ρ σ ()
  expand (on {φ} t) ρ σ p =
    F.expand φ p , sym (agree t (F.clauses φ) ρ σ (F.expand φ p))
  expand (add v w) = combine (expand v) (expand w)

  recover : (w : Walls φ) → Refines (split w) (compile-walls w)
  recover empty ρ σ ()
  recover (on {φ} t) ρ σ p = F.contract φ p , agree t (F.clauses φ) ρ σ p
  recover (add v w) = combine (recover v) (recover w)

  module Check (a : Expr Xs T) {φ} (w : Walls φ) where
    open CheckAt a using (Well; module Checked; module Test; module Checker)
    original = compile-walls w
    refined = split w

    module Translation = Refinement.From H (normal a) original refined (expand w) (recover w)
    open Translation public using (preserve; reflect; introduce; invert)

    -- Run the finite check on the specialization only. A conflict
    -- points back to both original rows at the failing substitution.
    open Test.Outcome (R.system original) public
    decide : Decide Xs → Result
    decide dx with Checker.check dx refined
    ... | inl ok = inl (reflect ok)
    ... | inr bad = inr (Translation.report bad)

    module Given (ok : Well refined) (M : Rules) (s : IsSet (Command S)) (J : Set) {V} (dv : Decide V)
        (u : ∀ {k} → Univalence k) (γ : P.El (left (Sem.For.Env M S s J V u Γ))) (α : J) where
      module Eval = B.SyntaxOf.In.Model S D H family M s J dv u γ α using (Result; read; module Interpret)
      module Before = B.SyntaxOf.In.Model.AtType S D H family M s J dv u γ α a using (module Given; preserves)
      module SourceTerm = Before.Given w (reflect ok) using (term; module Check; module Apply)
      module Change = Translation.CheckedBoth (reflect ok) ok using (module Interpret; module TermsAt)
      module Full = Change.Interpret M dv Eval.Result Eval.read using (adapt; module Apply)
      module After = Eval.Interpret.Block (normal a) refined ok using (walls; module Evaluate)
      module Target = Checked refined ok using (typed)

      module Apply {L} (lookup : L → Extension.Ext After.walls) where
        open After.Evaluate L lookup public using (Cube; variable₀; lam; eta; alias)
          renaming (reduce to whnf)
        -- Independently evaluate a selected original RHS, before
        -- specializing, unfolding or choosing the first active row.
        computes : ∀ p ρ σ (h : Holds φ σ) → whnf p ρ σ ≡ SourceTerm.term ρ σ h
        computes p ρ σ h = trans (After.Evaluate.boundary L lookup p ρ σ (fst match))
          (trans (Eval.Interpret.same (sym (snd match))
                    (Target.typed ρ σ (fst match)) witness)
                 (sym (Before.preserves w ρ σ h witness)))
          where
            match = expand w ρ σ h
            witness = SourceTerm.Check.typed ρ σ h
