{-# OPTIONS --safe --without-K #-}

-- The missing coherence for a bundle of probe tables can be
-- checked locally on the given comparisons. Only the projection
-- to the shared type must commute, even when it is a universe.
module Cartesian.Cocycle where

open import Foundation
open import Cartesian.Filling using (Box)
open import Cartesian.Uniform
open import Cartesian.Kripke using (AtDim; at-dim; one; arrow; hit; _∙_; module Category)
open import Cartesian.Bundle using (module Sum)
open import PathRules using (Rules)
open Box

private
  variable
    i : Level
    Z : Set i
    a b c d e : Z

  undo : (x : a ≡ b) (p : c ≡ b) → trans (trans x (sym p)) p ≡ x
  undo refl refl = refl

  -- Pasting a triangle with a square, in the two orientations.
  reverse : (x : a ≡ b) (y : a ≡ c) (f : b ≡ c) (p : d ≡ b) (q : e ≡ c) (g : d ≡ e) →
    trans x f ≡ y → trans g q ≡ trans p f →
    trans (trans x (sym p)) g ≡ trans y (sym q)
  reverse refl _ refl refl refl g refl h = trans (right g) h
    where
      right : (u : a ≡ b) → u ≡ trans u refl
      right refl = refl

  forward : (x : a ≡ b) (y : a ≡ c) (f : b ≡ c) (p : b ≡ d) (q : c ≡ e) (g : d ≡ e) →
    trans x f ≡ y → trans p g ≡ trans f q →
    trans (trans x p) g ≡ trans y q
  forward refl _ refl refl refl g refl h = h

module Boundary (R : Rules) {X i j} {Z : Set i} (A : Z → Line X j) {r φ}
                (b : Tube (Sum.total A) r φ) where
  open Sum.Boundary A b
  open Category R using (initial-map; module Under)
  private
    variable
      w v u : World X

  base-path : (f : w ⇒ v) → fst (cap (box b w)) ≡ fst (cap (box b v))
  base-path f = cong fst (base-res b f)

  edge : ∀ w h → fst (wall (box b w) (start r w) h) ≡ fst (cap (box b w))
  edge w h = cong fst (attach (box b w) h)

  face : ∀ {s t} (f : AtDim {w = w} {v} s t) h k →
    fst (wall (box b w) s h) ≡ fst (wall (box b v) t k)
  face {s = s} f h k = cong fst (wall-res b (arrow f) {s} (hit f) h k)

  record Coherent : Set (lsuc i) where
    field
      caps-compose : (f : w ⇒ v) (g : v ⇒ u) →
        trans (base-path f) (base-path g) ≡ base-path (chain f g)
      faces-compose : ∀ {s t a} (f : AtDim {w = w} {v} s t) (g : AtDim {w = v} {u} t a) h k l →
        trans (face f h k) (face g k l) ≡ face (f ∙ g) h l
      attaches : (f : w ⇒ v) (h : Side φ w) (k : Side φ v) →
        trans (face (at-dim {t = start r w} f (at-source f r)) h k) (edge v k)
        ≡ trans (edge w h) (base-path f)
      agrees : ∀ w t h k → cong fst (agree (box b w) t h k) ≡ face (one {w = w} t) h k
  open Coherent public

  module Along (D : Coherent) where
    private
      cap-fit : (f : w ⇒ v) → trans (cap-tag w) (base-path f) ≡ cap-tag v
      cap-fit {w} f = trans (caps-compose D (to w) f) (cong base-path (initial-map f))

      at-start : (f : w ⇒ v) → AtDim {w = w} {v} (start r w) (start r v)
      at-start f = at-dim f (at-source f r)

      source-fit : (f : w ⇒ v) (h : Side φ w) (k : Side φ v) →
        trans (side-tag w h) (face (at-start f) h k) ≡ side-tag v k
      source-fit {w} {v} f h k = reverse (cap-tag w) (cap-tag v) (base-path f)
        (edge w h) (edge v k) (face (at-start f) h k) (cap-fit f) (attaches D f h k)

      lift : (f : w ⇒ v) → AtDim {w = fresh w} {fresh v} (axis w) (axis v)
      lift f = at-dim (Under.lift-map f) refl

      set : ∀ w t → AtDim {w = fresh w} {w} (axis w) t
      set w t = at-dim (use t) refl

      lifted : ∀ (f : w ⇒ v) h k →
        fst (wall (box b (fresh w)) (axis w) (extend φ w h)) ≡
        fst (wall (box b (fresh v)) (axis v) (extend φ v k))
      lifted {w} {v} f h k = face (lift f) (extend φ w h) (extend φ v k)

      square : ∀ {s t} (f : AtDim {w = w} {v} s t) h k →
        trans (from-new w h s) (face f h k) ≡ trans (lifted (arrow f) h k) (from-new v k t)
      square {w} {v} {s} {t} f h k = trans
        (faces-compose D (set w s) f (extend φ w h) h k)
        (trans (cong (λ q → face q (extend φ w h) k) (Under.commute (arrow f) {s} (hit f)))
               (sym (faces-compose D (lift (arrow f)) (set v t) (extend φ w h) (extend φ v k) k)))

      top-fit : ∀ (f : w ⇒ v) h k → trans (top-tag w h) (lifted f h k) ≡ top-tag v k
      top-fit {w} {v} f h k = reverse (side-tag w h) (side-tag v k) (face (at-start f) h k)
        (from-new w h (start r w)) (from-new v k (start r v)) (lifted f h k)
        (source-fit f h k) (sym (square (at-start f) h k))

      wall-fit : ∀ {s t} (f : AtDim {w = w} {v} s t) h k →
        trans (wall-tag w s h) (face f h k) ≡ wall-tag v t k
      wall-fit {w} {v} {s} {t} f h k = forward (top-tag w h) (top-tag v k) (lifted (arrow f) h k)
        (from-new w h s) (from-new v k t) (face f h k) (top-fit (arrow f) h k) (square f h k)

    compatible : Compatible
    corner compatible w h = trans
      (cong (λ q → trans q (edge w h)) (undo (side-tag w h) (from-new w h (start r w))))
      (undo (cap-tag w) (edge w h))
    joint compatible w t h k = trans (cong (trans (wall-tag w t h)) (agrees D w t h k))
      (wall-fit (one {w = w} t) h k)
    lower compatible = cap-fit
    lateral compatible f {t} e h k = wall-fit (at-dim {t = t} f e) h k

    common : Common
    common = straighten compatible

    whole : (∀ z → Kan (A z)) → Filler b
    whole K = solve K common
