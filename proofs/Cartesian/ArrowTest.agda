{-# OPTIONS --safe --without-K #-}

-- A return family is tested at one shared input at a time, but
-- with all its local arguments and probes together. This suffices
-- at every type of inputs, and is exact for decidable shared inputs.
module Cartesian.ArrowTest where

open import Foundation
open import Cartesian.Uniform using (World)
open import Cartesian.Decision using (Decide; decided)
open import Cartesian.Container using (IsSet)
open import Cartesian.Bundle using (inject)
open import Cartesian.Anchored using (Joint; Separates)
open import Cartesian.Leaves using (module Control)
open import Cartesian.ProgramKan using (module Theorem)
open import Cartesian.ProbeTypes using (Code; family; pi; BasedFamily; module Model)
open import Cartesian.ProbeArrow using (module Interpretation)
open import Cartesian.ProbeTest using (module Test)
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules; module Derived)

module FamilyTest (R : Rules) {U} (eq : Decide U) {X i j}
          (A : Code (Model.Env R eq X) i) (D : family A j) where
  open Derived R using (funext)
  open Model R eq using (at-probe; AnchoredAt; Rows)
  open Test R eq using (Raw; module Criterion)
  Z = fst A
  B = fst D

  Marks : ∀ w x → B x → Set (i ⊔ j)
  Marks w x z = ∀ ρ (a : snd A (at-probe w ρ) x) → snd D (at-probe w ρ) x a z

  Local : Set (lsuc lzero ⊔ i ⊔ j)
  Local = ∀ w x → Separates (Marks w x) (Marks w x)

  each : BasedFamily A D → Local
  each h w x z u f g e = funext λ ρ → funext λ a →
    h (at-probe w ρ) x a z (u ρ a) (f ρ a) (g ρ a)
      (cong (λ d → fst d , fst (snd d) ρ a , snd (snd d) ρ a) e)

  pure : Local → AnchoredAt (pi A D)
  pure h w z u f g e = funext λ ρ → funext λ x → funext λ a →
    cong (λ k → k ρ a) (h w x (z x) (λ τ → u τ x) (λ τ → f τ x) (λ τ → g τ x)
      (cong (λ d → fst d x , (λ τ → fst (snd d) τ x) , (λ τ → snd (snd d) τ x)) e))

  module Runtime (S : Signature) (commands : IsSet (Command S)) where
    open Control R S commands using (Tree; TreeOf; Leaf; discrete-tree; module Delay)
    open Theorem R S commands using (returned; leaf)
    open Interpretation R S commands using (arrow)

    CodeAt = arrow A D

    -- Equalities of the entire arrow carry equal control trees
    -- at x. All return positions then belong to that same tree.
    protected : Local → AnchoredAt CodeAt
    protected h w z u f g e = funext λ ρ → funext λ x → funext λ a → funext λ l →
      cong (λ k → k ρ a) (h w x (snd (z x) l) (λ τ b → u τ x b l)
        (λ τ b → f τ x b l) (λ τ b → g τ x b l)
        (cong (λ k → k l) (inject {A = labels x} discrete-tree (cong (pack x) e))))
      where
        labels : Z → Tree → Set (i ⊔ j)
        labels x s = Leaf s → Joint (Marks w x) (Marks w x)

        pack : ∀ x → Joint (Rows CodeAt w) (Rows CodeAt w) → Σ Tree (labels x)
        pack x (c , v , y) = fst (c x) , λ l →
          snd (c x) l , (λ τ b → v τ x b l) , (λ τ b → y τ x b l)

    -- Repeated copies of a returned value test the pure product.
    -- This direction works even for arbitrary higher inputs.
    reflects : AnchoredAt CodeAt → AnchoredAt (pi A D)
    reflects s w z u f g e = funext λ ρ → funext λ x → funext λ a →
      cong (λ k → k ρ x a leaf) (s w (λ x → returned , λ _ → z x)
        (λ τ y b _ → u τ y b) (λ τ y b _ → f τ y b) (λ τ y b _ → g τ y b)
        (cong (λ d → (λ y → returned , (λ _ → fst d y)) ,
          (λ τ y b _ → fst (snd d) τ y b) , (λ τ y b _ → snd (snd d) τ y b)) e))

    to-pure : Raw CodeAt → Raw (pi A D)
    to-pure K = Criterion.Build.all (pi A D) (reflects (Criterion.necessary-all CodeAt K))

    -- A partial program can single out x without furnishing
    -- return values at any other input. Its other trees are silent.
    module Isolate (equal : Decide Z) (w : World X) (x : Z) where
      private
        shape : B x → ∀ y → Dec (x ≡ y) → TreeOf (B y)
        shape z .x (yes refl) = returned , λ _ → z
        shape z y (no _) = Delay.tree , λ l → abort (Delay.empty l)

        marks : ∀ z → Marks w x z → ∀ y (d : Dec (x ≡ y)) ρ (a : snd A (at-probe w ρ) y) →
          ∀ l → snd D (at-probe w ρ) y a (snd (shape z y d) l)
        marks z u .x (yes refl) ρ a _ = u ρ a
        marks z u y (no _) ρ a l = abort (Delay.empty l)

        tag : B x → fst CodeAt
        tag z y = shape z y (equal x y)
        put : ∀ z → Marks w x z → Rows CodeAt w (tag z)
        put z u ρ y = marks z u y (equal x y) ρ

        self : equal x x ≡ yes refl
        self with equal x x
        ... | yes p = cong yes (decided equal p refl)
        ... | no n = abort (n refl)

        read : ∀ z f g → put z f ≡ put z g → f ≡ g
        read z f g e = funext λ ρ → funext λ a →
          cong (λ k → k leaf)
            (subst (λ d → marks z f x d ρ a ≡ marks z g x d ρ a) self
              (cong (λ k → k ρ x a) e))

      reflects-at : AnchoredAt CodeAt → Separates (Marks w x) (Marks w x)
      reflects-at s z u f g e = read z f g (s w (tag z) (put z u) (put z f) (put z g)
        (cong (λ d → tag (fst d) , put (fst d) (fst (snd d)) , put (fst d) (snd (snd d))) e))

    necessary : Decide Z → Raw CodeAt → Local
    necessary equal K w x = Isolate.reflects-at equal w x (Criterion.necessary-all CodeAt K)

    module Sufficient (h : Local) = Criterion.Build CodeAt (protected h)
