{-# OPTIONS --safe --without-K --two-level #-}

-- A two-stage observation. The first hcom actually changes a
-- local identity witness. The second type refers to that proof.
module Cartesian.ObserverWalls where

open import Foundation hiding (cast)
open import Purity.Lattice using (pure)
open import Cartesian.ObserverSyntax using (Equality; strict; line; module Language)
open import Cartesian.ObserverComposition using (more; module LanguageAt)
import Cartesian.ObserverComposition as H
import Cartesian.Observers as O
import Cartesian.ObserverExamples as E
import Cartesian.ObserverModel as Sem
open import Cartesian.PointedEquality using (Mark; keep; other)
open import Cartesian.Paired using (l) renaming (first to lhs)
open import Cartesian.Faces using (Dim; end; surface; const)
open import Cartesian.Decision using (Decide)
open import Cartesian.Container using (IsSet)
open import Cartesian.PointedGlue using (Univalence)
open import Task.Tree using (Command; Signature)
open import PathRules using (Rules)

private
  flag : ∀ {i} {X : Set i} {F : X → Set i} {x y a b p} → Mark F x a y b p → Bool
  flag keep = true
  flag other = false

module For (M : Rules) (S : Signature) (s : IsSet (Command S))
    {X V : Set} (eq : Decide V) (u : ∀ {i} → Univalence i) where
  open Language S
  open LanguageAt S X
  open O.For M S s (X → Dim V) V u using (empty; module Boolean)
  open E.For M S s (X → Dim V) V u using (captured; Δ₀; give) renaming (C to Function)
  open Sem.For M S s (X → Dim V) V u using (term)
  open H.For M S s {X} eq u using (module Stage; module Observe; Inputs; run; defaults)
  module C = Observe {Γ = ε} (atom ⊤) (atom Bool) empty using (ctx)

  Proof = Eq strict captured captured
  Γ₁ = Δ₀ ▻ Proof
  Again : Ty Γ₁ lzero
  Again = Eq strict top top
  first-use : Tm Γ₁ pure (atom Bool)
  first-use = cast atom-sub (transport (atom Bool) (cast (eq-sub drop) top) (cast (inverse atom-sub) (literal true)))
  second-use : Tm (Γ₁ ▻ Again) pure (atom Bool)
  second-use = cast atom-sub (transport (atom Bool) (cast (eq-sub drop) top)
    (cast (inverse atom-sub) (cast atom-sub (use first-use drop))))
  tail : Program Bool Γ₁
  tail = let-hcom Again (same strict top) (end true) (end false) (surface (const false)) (finish second-use)
  test : Program Bool Δ₀
  test = let-hcom Proof (same strict captured) (end false) (end true) (surface (const true)) tail

  module Case (b : Bool) where
    γ = lhs (C.ctx (Boolean.now b))
    module Step = Stage Proof (same strict captured) (end false) (end true) (surface (const true)) γ
      using (module Op; next)
    open Step.Op using (Walls; constant; result; module Part)
    vary : Walls
    Part.System.side (vary α) _ = (refl , λ { (end false) → keep ; _ → other }) , refl
    Part.System.agree (vary α) _ _ = refl

    distinct : ¬ (result constant (end true) ≡ result vary (end true))
    distinct p = impossible (cong (λ z → flag (snd z (λ _ → end false))) p)
      where
        impossible : true ≡ false → ⊥
        impossible ()

    choices : Walls → Inputs test γ
    choices w = more w (defaults tail (Step.next w))
    observed : ∀ w → run test γ (choices w) ≡ true
    observed w = refl

  -- The motive literally mentions the proof variable. Its base
  -- case has a visible reflexivity mark. Weak induction returns
  -- the default mark, yet the syntax supplies a Path back.
  module Induction (b : Bool) where
    module With (k : Equality) where
      D : Ty (ε ▻ Function ▻ paths k (give b)) lzero
      D = Eq strict top top
      evidence = same k (give b)
      Result = D [ at-proof evidence ]
      base : Tm ε pure Result
      base = cast (inverse (eq-sub (at-proof evidence))) (same strict (use top (at-proof evidence)))
      result : Tm ε pure Result
      result = induct D base evidence

    strict-computes : term (With.result strict) ≡ term (With.base strict)
    strict-computes = refl
    path-computes : Tm ε pure (Eq line (With.result line) (With.base line))
    path-computes = weak-compute (With.D line) (With.base line)
    different : ¬ (l (term (With.result line)) ≡ l (term (With.base line)))
    different p = impossible (cong (λ d → flag (snd d (λ _ → end false) tt tt)) p)
      where
        impossible : false ≡ true → ⊥
        impossible ()
