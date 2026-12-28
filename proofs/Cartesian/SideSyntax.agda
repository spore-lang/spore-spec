{-# OPTIONS --safe --without-K --two-level #-}

-- Intrinsically typed, resolved expressions for a cap or a side.
-- References to ordinary syntax carry conversion derivations to
-- the chosen residual symbols. No semantic equations are inputs.
module Cartesian.SideSyntax where

open import Foundation hiding (cast)
open import Agda.Primitive using (SSetω)
open import Purity.Lattice using (pure)
open import Task.Tree using (Signature)
open import Cartesian.Faces using (Dim; Cof; _+ᵈ_; either; surface; const)
open import Cartesian.Decision using (Decide)
open import Cartesian.ObserverSyntax using (line; module Language)
open import Cartesian.SideTerms using (Symbols; module Syntax)
open import Cartesian.CheckSystem using (Cover; vacant; one; union)
open import Cartesian.CheckSides using (module Checks)

module Source (S : Signature) (K : Symbols) (level : Symbols.Sort K → Level) where
  open Language S
  open Syntax K hiding (atom)
  open Checks K
  private
    variable
      X : Set
      T : Sort
      φ : Cof X

  -- All symbols at one step are typed in the current ordinary
  -- context. The two input sorts of an operation may differ.
  record Scope {g} (Γ : Ctx g) : SSetω where
    field
      type : ∀ T → Ty Γ (level T)
      value : Vertex T → Tm Γ pure (type T)
      path : (e : Edge T) → Tm Γ pure (Eq line (value (ends e false)) (value (ends e true)))
      op : (f : Op T) → Tm Γ pure (maps (type (dom f)) (maps (type (arg f)) (type T)))

  module In {g} {Γ : Ctx g} (D : Scope Γ) where
    open Scope D public
    module N = Syntax K using (atom)
    data Expr (X : Set) (T : Sort) : SSetω where
      leaf : (v : Vertex T) (x : Tm Γ pure (type T)) → x ≃ value v → Expr X T
      at-path : (e : Edge T) (p : Tm Γ pure (Eq line (value (ends e false)) (value (ends e true)))) →
                p ≃ path e → Dim X → Expr X T
      at-refl : (v : Vertex T) (p : Tm Γ pure (Eq line (value v) (value v))) →
                p ≃ same line (value v) → Dim X → Expr X T
      call-op : (f : Op T) (t : Tm Γ pure (maps (type (dom f)) (maps (type (arg f)) (type T)))) →
                t ≃ op f → Expr X (dom f) → Expr X (arg f) → Expr X T
      -- Full application of a dimension abstraction. The environment
      -- includes the identity on any ambient dimensions in the body.
      beta : ∀ {Y} → Expr Y T → (Y → Dim X) → Expr X T

    -- Residual forms have no transparent heads or dimension redexes.
    normal : Expr X T → Normal X T
    normal (leaf v _ _) = N.atom v
    normal (at-path e _ _ d) = project e d
    normal (at-refl v _ _ _) = N.atom v
    normal (call-op f _ _ a b) = node f (normal a) (normal b)
    normal (beta a σ) = sub σ (normal a)

    -- A pure reference term for comparison with an observation.
    -- It is *not* a dimension computation rule.
    reference : Expr X T → Tm Γ pure (type T)
    reference (leaf v _ _) = value v
    reference (at-path e _ _ _) = value (ends e false)
    reference (at-refl v _ _ _) = value v
    reference (call-op f _ _ a b) = apply-map (apply-map (op f) (reference a)) (reference b)
    reference (beta a _) = reference a

    data Sides (X : Set) (T : Sort) : Cof X → SSetω where
      empty : Sides X T (surface (const false))
      on : ∀ {φ} → Expr (⊤ +ᵈ X) T → Sides X T φ
      append : ∀ {φ ψ} → Sides X T φ → Sides X T ψ → Sides X T (either φ ψ)

    compile : Sides X T φ → Cover X (Line X T) φ
    compile empty = vacant
    compile (on t) = one (normal t)
    compile (append a b) = union (compile a) (compile b)

    module Check {X T φ} (r : Dim X) (a : Expr X T) (w : Sides X T φ) where
      module B = Box r (normal a) using (check; Compatible; Conflict; reject; module Outcome)
      open B.Outcome (compile w) public
      decide : Decide X → Result
      decide dx = B.check dx (compile w)
      Valid = B.Compatible (compile w)
      bad : ∀ result → ¬ Pass result → ¬ Valid
      bad result n = B.reject (compile w) (failure result n)
