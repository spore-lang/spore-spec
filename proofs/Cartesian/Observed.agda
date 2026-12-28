{-# OPTIONS --safe --without-K #-}

-- A single reading can be taken on an actual cube if it is the
-- identity reading of some table on the probe cube. Neither the
-- table nor the witness of this fact has to be unique.
module Cartesian.Observed where

open import Foundation
open import Cartesian.Faces using (var; _·_)
open import Cartesian.Uniform using (World; world)
open import Cartesian.Decision using (Decide)
open import Cartesian.Container using (IsSet)
open import Cartesian.ProbeTypes using (Code; family; pi; module Model)
open import Cartesian.ProbeTest using (module Test)
open import Cartesian.ArrowTest using (module FamilyTest)
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules; module Derived)

module AtProbe (R : Rules) {U} (eq : Decide U) {X i} (A : Code (Model.Env R eq X) i) where
  open Derived R using (funext)
  open Model R eq using (Env; Query; Rows; at-probe; unit-at; module Family)
  open Test R eq using (Raw; module Criterion; module Extend)
  H = snd A

  Table : Env X → fst A → Set i
  Table α = Rows A (world U α)

  read : ∀ α x → Table α x → H α x
  read α x = Family.anchor (λ γ → H γ x) α

  Witness : ∀ α x → H α x → Set i
  Witness α x a = Σ (Table α x) λ h → read α x h ≡ a

  Covered : Set i
  Covered = ∀ α x a → Witness α x a

  -- Allowing a larger witnessing cube gives exactly the same
  -- premise. Project the entire cube, then read the identity.
  realize : ∀ (w : World X) ρ x (h : Rows A w x) → Witness (at-probe w ρ) x (h ρ)
  realize w ρ x h = G.restrict-to (G.down w ρ) h , G.recovers w ρ h
    where module G = Family (λ γ → H γ x) using (restrict-to; down; recovers)

  module Returns {j} (D : family A j) where
    open FamilyTest R eq A D using (Local; Marks; pure; module Runtime)
    B = fst D
    K = snd D

    -- This is the actual return family along the represented
    -- argument, also at every later probe β.
    along : ∀ α x → Table α x → Code (Env U) j
    along α x h = B x , λ β z → K (β · α) x (h β) z

    ReturnKan : Set (i ⊔ lsuc j)
    ReturnKan = ∀ α x h → Raw (along α x h)

    private
      module Read (w : World X) (ρ : Query w) (x : fst A) (h : Table (at-probe w ρ) x) where
        α = at-probe w ρ
        module Result = Extend (along α x h) using (V; ι; separates)

        module E (z : B x) where
          module G = Family (λ γ → ∀ b → K γ x b z) using (anchor; restrict-to; down; recovers)
          apply : Marks w x z → Result.V z
          apply g β = G.restrict-to (G.down w ρ) g β (h β)

          point : ∀ g → G.anchor α (G.restrict-to (G.down w ρ) g) (read α x h)
                       ≡ g ρ (read α x h)
          point g = cong (λ q → q (read α x h)) (G.recovers w ρ g)

          detect : ∀ f g → apply f ≡ apply g → f ρ (read α x h) ≡ g ρ (read α x h)
          detect f g e = trans (sym (point f)) (trans
            (run (unit-at α) (G.restrict-to (G.down w ρ) f var)
              (G.restrict-to (G.down w ρ) g var) (h var) (cong (λ k → k var) e)) (point g))
            where
              run : ∀ {a b} (p : a ≡ b) (f g : ∀ y → K a x y z) u → f u ≡ g u →
                subst (λ γ → ∀ y → K γ x y z) p f (subst (λ γ → H γ x) p u) ≡
                subst (λ γ → ∀ y → K γ x y z) p g (subst (λ γ → H γ x) p u)
              run refl f g u l = l

    local : Covered → ReturnKan → Local
    local cover fills w x z u f g e = funext λ ρ → funext λ a →
      let α = at-probe w ρ
          (h , p) = cover α x a
          project = Read.E.apply w ρ x h
          q = Read.Result.separates w ρ x h (fills α x h (Read.Result.ι w ρ x h)) z
                (project z u) (project z f) (project z g)
                (cong (λ d → fst d , project (fst d) (fst (snd d)) , project (fst d) (snd (snd d))) e)
      in subst (λ b → f ρ b ≡ g ρ b) p (Read.E.detect w ρ x h z f g q)

    module Given (cover : Covered) (fills : ReturnKan) where
      pure-test = pure (local cover fills)
      module Pure = Criterion.Build (pi A D) pure-test using (whole; all; stable)
      module Protected (S : Signature) (s : IsSet (Command S)) =
        Runtime.Sufficient S s (local cover fills) using (whole; all; stable)
