{-# OPTIONS --safe --without-K #-}

-- Keep the given local boundary. All the comparison paths of its
-- image in the sum are constant in the first projection. This is
-- stronger than agreement of their endpoints when Z has loops.
module Cartesian.Tagged where

open import Foundation
open import Cartesian.Uniform
open import Cartesian.Filling using (Box)
open import Cartesian.Kripke using (AtDim; at-dim; one; arrow; hit; _∙_)
open import Cartesian.Bundle using (module Sum)
open import Cartesian.Cocycle using (module Boundary)
open import PathRules using (Rules)
open Box

module Given (R : Rules) {X i j} {Z : Set i} (A : Z → Line X j)
             (z : Z) {r φ} (b : Tube (A z) r φ) where
  tagged = Sum.Fixed.lift A z b
  open Sum.Boundary A tagged
  open Boundary R A tagged
  open Coherent
  private
    variable
      w v : World X

    flat : ∀ {B : Z → Set j} {x y : B z} (p : x ≡ y) →
      cong fst (cong (λ u → _,_ {A = Z} {B = B} z u) p) ≡ refl
    flat refl = refl

    outer : (f : w ⇒ v) → base-path f ≡ refl
    outer {v = v} f = flat {λ x → El (A x) v (start r v)} (base-res b f)

    at-edge : ∀ w h → edge w h ≡ refl
    at-edge w h = flat {λ x → El (A x) w (start r w)} (attach (box b w) h)

    at-face : ∀ {s t} (f : AtDim {w = w} {v} s t) h k → face f h k ≡ refl
    at-face {v = v} {s} {t} f h k = flat {λ x → El (A x) v t} (wall-res b (arrow f) {s} (hit f) h k)

    join : ∀ {p q : z ≡ z} → p ≡ refl → q ≡ refl → trans p q ≡ refl
    join refl refl = refl

  coherent : Coherent
  caps-compose coherent f g = trans (join (outer f) (outer g)) (sym (outer (chain f g)))
  faces-compose coherent f g h k l =
    trans (join (at-face f h k) (at-face g k l)) (sym (at-face (f ∙ g) h l))
  attaches coherent {w} {v} f h k =
    trans (join (at-face (at-dim {t = start r w} f (at-source f r)) h k) (at-edge v k))
      (sym (join (at-edge w h) (outer f)))
  agrees coherent w t h k = trans (flat {λ x → El (A x) w t} (agree (box b w) t h k))
    (sym (at-face (one {w = w} t) h k))

  module C = Along coherent using (common; compatible; whole)
  normalized = parts C.common

  private
    back-to : ∀ {B : Z → Set j} {x y : B z} (p : _≡_ {A = Σ Z B} (z , x) (z , y)) →
      cong fst p ≡ refl → x ≡ y
    back-to {B} {x} p q = trans (sym (cong (λ e → subst B e x) q)) (over p)
      where
        over : ∀ {a} (e : (z , x) ≡ a) → subst B (cong fst e) x ≡ snd a
        over refl = refl

    via : ∀ w h t → from-new w h t ≡ refl
    via w h t = at-face (at-dim {t = axis w} (use t) refl) (extend φ w h) h

    stays : ∀ w t h → wall-tag w t h ≡ refl
    stays w t h = join (join (join (outer (to w)) (cong sym (at-edge w h)))
      (cong sym (via w h (start r w)))) (via w h t)

  -- Compare fillings at identical boundary values. The witnesses
  -- in normalized and b need not be identical.
  adapt : Filler b → Filler normalized
  fill (adapt d) = fill d
  same (adapt d) w = trans (same d w) (sym (back-to (bottom C.common w)
    (trans (projects-cap C.compatible w) (outer (to w)))))
  on-wall (adapt d) w t p = trans (on-wall d w t p) (sym (back-to (sides C.common w t p)
    (trans (projects-wall C.compatible w t p) (stays w t p))))
  natural (adapt d) = natural d
