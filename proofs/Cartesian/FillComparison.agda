{-# OPTIONS --safe --without-K #-}

-- A chosen point matters only at a reading constrained by
-- neither an attached wall nor the source diagonal. This
-- comparison principle does not truncate the space of values.
module Cartesian.FillComparison where

open import Foundation
open import Cartesian.Uniform
open import Cartesian.Faces using (Dim; Cof; Active; act-dim; act-assoc; _·_)
open import Cartesian.Decision using (Decide; module Test)
open import Cartesian.Pointed using (Type; forget; point)
open import Cartesian.ProbeTypes using (module Model)
open import Cartesian.Axis using (module Display)
import Cartesian.Tagged as Tagged
open import Cartesian.PointedKan using (module Cubes)
open import PathRules using (Rules; module Derived)

module Given (R : Rules) {V} (eq : Decide V) {X i}
             (A : Type (Display.Place R eq X) i) (z : fst A) where
  open Derived R using (funext)
  open Model R eq using (Query; at-probe)
  open Display R eq using (fibre; read; follow; place-set; module Readings; module With)
  open Test eq using (active?; coord?)
  C = forget A
  L = fibre C z
  open Readings C using (extract; observe; recover; composite)
  module K = With.AtTag C (Cubes.For.move-at R eq A) z using (kan)

  down : ∀ (w : World X) (ρ : Query w) → w ⇒ world V (at-probe w ρ)
  down w ρ = move ρ (λ _ → refl)

  private
    recovered : ∀ w t x ρ → extract (read w t ρ) z (res L (down w ρ) {t} refl x) ≡ x ρ
    recovered w t x ρ = trans (cong (extract (read w t ρ) z) (funext λ β →
      cong (λ p → subst (λ a → snd C a z) p (x (β · ρ)))
        (place-set (follow (down w ρ) {t} refl β) (composite w t ρ β)))) (recover w t z x ρ)

  module AtBox {r φ} (b : Tube L r φ) where
    Default : Filler b → Set (lsuc lzero ⊔ i)
    Default d = ∀ w t ρ → ¬ Active φ (at-probe w ρ) → ¬ (act-dim (at-probe w ρ) r ≡ act-dim ρ t) →
      fill d w t ρ ≡ point A (read w t ρ) z

    chosen : Default (K.kan b)
    chosen w t ρ vacant away with active? φ (at-probe w ρ)
    ... | yes p = abort (vacant p)
    ... | no _ with coord? (act-dim ρ (start r w)) (act-dim ρ t)
    ...   | yes p = abort (away (trans (sym (act-assoc ρ (env w) r)) p))
    ...   | no _ = refl

    module Compare (d e : Filler b) (x : Default d) (y : Default e) where
      private
        at-cap : ∀ w t → start r w ≡ t → fill d w t ≡ fill e w t
        at-cap w ._ refl = trans (same d w) (sym (same e w))

        at-probe′ : ∀ w t ρ →
          let v = world V (at-probe w ρ)
              u = act-dim ρ t
          in fill d v u ≡ fill e v u → fill d w t ρ ≡ fill e w t ρ
        at-probe′ w t ρ p = trans (sym (recovered w t (fill d w t) ρ))
          (trans (cong (extract (read w t ρ) z)
            (trans (natural d (down w ρ) {t} refl) (trans p (sym (natural e (down w ρ) {t} refl)))))
            (recovered w t (fill e w t) ρ))

        each : ∀ w t ρ → fill d w t ρ ≡ fill e w t ρ
        each w t ρ with active? φ (at-probe w ρ)
        ... | yes p = at-probe′ w t ρ (trans (on-wall d _ _ p) (sym (on-wall e _ _ p)))
        ... | no n with coord? (act-dim (at-probe w ρ) r) (act-dim ρ t)
        ...   | yes p = at-probe′ w t ρ (at-cap _ _ p)
        ...   | no m = trans (x w t ρ n m) (sym (y w t ρ n m))

      equal : ∀ w t → fill d w t ≡ fill e w t
      equal w t = funext (each w t)

    preserves : ∀ d → Default d → ∀ w t → fill d w t ≡ fill (K.kan b) w t
    preserves d p = Compare.equal d (K.kan b) p chosen

    module T = Tagged.Given R (fibre C) z b using (tagged; coherent; normalized; adapt)
    module Solver = Cubes.For.Fill R eq A T.tagged using (from-paths)
    result = Solver.from-paths T.coherent

  -- Abstract the boundary before comparing the full algorithms.
  -- The normalization of an actual open term can be arbitrarily large.
  tagged : ∀ {r φ} (b : Tube L r φ) (d : Filler b) → AtBox.Default b d →
    ∀ w t → (z , fill d w t) ≡ fill (AtBox.result b) w t
  tagged b d p w t = cong (z ,_) (AtBox.preserves (AtBox.T.normalized b)
    (AtBox.T.adapt b d) p w t)
