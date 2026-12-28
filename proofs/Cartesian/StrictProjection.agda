{-# OPTIONS --safe --without-K --two-level #-}

-- Strict acquisition sits outside a residual dimension abstraction.
-- Projection and view conversion are pure actions on the returned
-- value. The program may instead request a command or never return.
module Cartesian.StrictProjection where

open import Foundation
open import Task.Tree using (Signature; Command; Reply)
open import Cartesian.Container using (IsSet)
open import Cartesian.Traces using (module Trees)
open import Cartesian.Sequencing using (module For)
open import Cartesian.Faces using (Dim; _+ᵈ_; merge; _·_)
open import Cartesian.Decision using (Decide)
open import Cartesian.BoundaryTerms using (Heads; module Terms)
open import Cartesian.BoundaryRules using (module Source)
open import Cartesian.SideTerms using (module Syntax)
import Cartesian.BoundaryModel as Model
import Cartesian.Extension as E
open import PathRules using (Rules; module Derived)

module Run (M : Rules) (S : Signature) (s : IsSet (Command S)) where
  open Trees M S s using (Program; module Map; module Silent; map-compose; silent-map)
  open For M S s using (ask; now; requested; bind; left; before; relabel)
  open Derived M using (funext)

  module Let {i j} {A : Set i} {B : Set j} (store : A → B) where
    save : Program A → Program B
    save = Map.lift store

    -- Any continuation can use the saved value zero, one or many times.
    once : ∀ {k} {Y : Set k} p (use : B → Program Y) →
      bind (save p) use ≡ bind p (λ x → use (store x))
    once p = before p store

    unused : ∀ {k} {Y : Set k} p (q : Program Y) →
      bind (save p) (λ _ → q) ≡ bind p (λ _ → q)
    unused p q = once p (λ _ → q)

    one-request : ∀ {k} {Y : Set k} c (f : Reply S c → A) (use : B → Program Y) →
      bind (save (ask c (now ∘ f))) use ≡ ask c (λ v → use (store (f v)))
    one-request c f use = trans (once (ask c (now ∘ f)) use)
      (trans (requested c (now ∘ f) (use ∘ store))
        (cong (ask c) (funext λ v → left (f v) (use ∘ store))))

    diverges : save (Silent.z A) ≡ Silent.z B
    diverges = silent-map store

  module Prefix {K T V i} (H : Heads K T) (dv : Decide V)
      (B : Syntax.Normal K V T → Set i)
      (read : (e : Terms.Expr H V) → B (Terms.tag H e))
      {I X Δ} (θ : I → Dim Δ) (a : Source.TypeIndex H (I +ᵈ X) Δ)
      {φ} (w : Source.Rows H (I +ᵈ X) Δ φ) (ok : Source.AtType.Well H (I +ᵈ X) Δ a w)
      {L} (lookup : L → E.Ext (Model.Over.Block.walls H dv B read a w ok)) where
    module Partial = Model.Over.Prefix H dv B read θ a w ok lookup
    open Partial using (apply; stored; grouped; original; module Full; module P)
    open Full.Evaluate L lookup using (Cube)
    open Let stored public using (save; once; unused; one-request; diverges)

    project : Program Cube → ∀ ρ σ → Program (P.residual ρ σ)
    project z ρ σ = Map.lift (λ p → E.apply p ρ σ) (save z)

    complete : ∀ z ρ σ → project z ρ σ ≡ Map.lift (λ p → apply p ρ σ) z
    complete z ρ σ = trans (map-compose stored (λ p → E.apply p ρ σ) z)
      (cong (λ f → Map.lift f z) (funext λ p → sym (grouped p ρ σ)))

    -- Even if the original wall determines the answer, obtaining
    -- the cube cannot be erased by the boundary reduction.
    on-face : ∀ z ρ σ h → project z ρ σ ≡
      bind z (λ _ → now (Full.clause ρ (merge (ρ · θ) σ) h))
    on-face z ρ σ h = trans (complete z ρ σ) (trans (relabel z (λ p → apply p ρ σ))
      (cong (bind z) (funext λ p → cong now (original p ρ σ h))))
