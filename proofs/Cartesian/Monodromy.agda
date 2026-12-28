{-# OPTIONS --safe --without-K #-}

-- Exact obstruction to raw boxes in the pointed universe. The
-- default reading is a global section, hence every loop fixes it.
-- A loop must then fix every reading that occurs on a cube.
module Cartesian.Monodromy where

open import Foundation
open import Cartesian.Faces using (Dim; _+ᵈ_)
open import Cartesian.Uniform using (world; World; Kan)
open import Cartesian.Anchored using (module Criterion)
open import Cartesian.ProbeTypes using (Based; module Model)
open import Cartesian.Observed using (module AtProbe)
open import Cartesian.Pointed using (Type; forget; point)
open import Cartesian.PointedKan using (module Cubes)
import Cartesian.Pointed as P
open import Cartesian.Decision using (Decide)
open import Cartesian.ProbeLines using (Finite; equal; module Probe)
open import Cartesian.BindAxis using (module Bind)
open import Cartesian.ProbeTest using (module Test)
import Cartesian.BoundNames as Names
open import PathRules using (Rules; module Derived)

private
  variable
    X J : Set
    i j : Level

Fixed : {Z : Set i} (H : Z → Set j) → Set (i ⊔ j)
Fixed {Z = Z} H = ∀ (z : Z) (p : z ≡ z) (u : H z) → subst H p u ≡ u

Stationary : Type J i → Set i
Stationary {J} A = ∀ α → Fixed (snd (forget A) α)

private
  section : ∀ {Z : Set i} {H : Z → Set j} (d : ∀ z → H z) {x y} (p : x ≡ y) →
    subst H p (d x) ≡ d y
  section d refl = refl

  apply : ∀ {Z : Set i} {H : Z → Set j} {G : Z → Set i} (f : ∀ z → H z → G z)
      {x y} (p : x ≡ y) (a : H x) → subst G p (f x a) ≡ f y (subst H p a)
  apply f refl a = refl

module Marked {J i} (A : Type J i) where
  H = snd (forget A)
  based : Stationary A → Based (forget A)
  based h α = Criterion.separates (H α) (H α) λ z p _ _ → h α z p

  stationary : Based (forget A) → Stationary A
  stationary h α z p = Criterion.fixes (H α) (H α) (h α) z p (point A α z)
    (section {H = H α} (point A α) p)

module For (M : Rules) {V} (eq : Decide V) where
  open Derived M using (funext)
  open Model M eq using (Env; Rows; at-probe; AnchoredAt)
  open Test M eq using (Raw) renaming (module Criterion to Check)
  open Bind M eq using (eval; module Along)
  open Probe M eq using (Travel)
  open Cubes M eq using () renaming (module For to Action)

  module AtType {X i} (A : Type (Env X) i) where
    C = forget A
    open AtProbe M eq C using (Table; read; Covered; realize)
    module Tests = Names.Family M eq C using (All; fixed)
    open Tests public using (All)
    H = snd C
    Visible : Set i
    Visible = ∀ α z (p : z ≡ z) (t : Table α z) → subst (H α) p (read α z t) ≡ read α z t

    travel : Travel C
    travel l s t z _ = point A _ z

    -- No assumption of finiteness of either block of names.
    necessary : All → Visible
    necessary K α z p t = trans (apply {H = Table α} {G = H α} (read α) p t)
      (cong (read α z) (fixed z p (d z) (section {H = Table α} d p) t))
      where
        d : ∀ z → Table α z
        d z ρ = point A (at-probe (world V α) ρ) z
        fixed = Criterion.fixes (Table α) (Table α)
          (Check.necessary-all C (Tests.fixed K) (world V α))

    local : Visible → AnchoredAt C
    local h w = Criterion.separates (Rows C w) (Rows C w)
      (λ z p _ _ x → funext λ ρ →
        let α = at-probe w ρ
        in trans (sym (apply {H = Rows C w} {G = H α} (λ _ d → d ρ) p x))
                 (read-at z p x ρ))
      where
        read-at : ∀ z (p : z ≡ z) (x : Rows C w z) ρ →
          subst (H (at-probe w ρ)) p (x ρ) ≡ x ρ
        read-at z p x ρ with realize w ρ z x
        ... | t , e = subst (λ y → subst (H (at-probe w ρ)) p y ≡ y) e (h _ z p t)

    module Given (h : Visible) where
      raw : Raw C
      raw = Check.Build.all C (local h)

      module Axis {Y} (δ : X → Dim (⊤ +ᵈ Y)) =
        Along.Build δ C raw (Action.move-at (P.pull (eval δ) A)) using (whole; coe; module Reindex)
      sufficient : All
      sufficient = Axis.whole

    detects : Covered → All → Stationary A
    detects cover K α z p u with cover α z u
    ... | t , e = subst (λ y → subst (H α) p y ≡ y) e (necessary K α z p t)

    from-loops : Stationary A → All
    from-loops h = Given.sufficient (λ α z p t → h α z p (read α z t))

module FiniteProbe (M : Rules) {V} (k : Finite V) {X i} (A : Type (Model.Env M (equal k) X) i) where
  open For.AtType M (equal k) A public using (All; from-loops; module Given)
  open For.AtType M (equal k) A using (detects; travel)
  to-loops : All → Stationary A
  to-loops = detects (Probe.covered M (equal k) k (forget A) travel)
