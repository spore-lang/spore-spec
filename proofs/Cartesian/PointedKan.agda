{-# OPTIONS --safe --without-K #-}

-- Filling and independent substitution for the same universe of
-- codes at every level. Compatibility concerns the shared paths
-- on an input box, not the existence of any filling of that box.
module Cartesian.PointedKan where

open import Foundation
open import Cartesian.Uniform
open import Cartesian.Faces using (Dim; act-dim; end)
open import Cartesian.Container using (IsSet)
open import Cartesian.Decision using (Decide)
open import Cartesian.Bundle using (module Sum)
open import Cartesian.Cocycle using (module Boundary)
open import Cartesian.Context using (Transport; travel) renaming (point to input)
open import Cartesian.Pointed hiding (El; computes; pull; module Change; module Runtime)
import Cartesian.Pointed as P
open import Cartesian.Axis using (module Display)
open import Cartesian.AxisProduct using (module Products)
open import Cartesian.FrozenProbe using (module Represent)
open import Cartesian.ProbeTypes using (module Model)
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules; module Derived)

-- A new comparison along a substitution must itself lie over the
-- prescribed path, even if that path has nontrivial higher cells.
module Result {X i j} {Z : Set i} (A : Z → Line X j) {r φ} (b : Tube (Sum.total A) r φ) where
  open Sum.Boundary A b
  record Aligned (d : Filler b) : Set (lsuc i) where
    field
      over : ∀ w t → start-tag ≡ fst (fill d w t)
      cap : ∀ w → trans (over w (start r w)) (cong fst (same d w)) ≡ cap-tag w
      wall : ∀ w t h → trans (over w t) (cong fst (on-wall d w t h)) ≡ wall-tag w t h
      step : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u) →
        trans (over w t) (cong fst (natural d f {t} e)) ≡ over v u
  open Aligned

  private
    project : ∀ {w t z} {x y : El (A z) w t} {u : El (Sum.total A) w t}
      (e : x ≡ y) (p : (z , y) ≡ u) →
      cong fst (trans (cong (z ,_) e) p) ≡ cong fst p
    project refl p = refl

    stays : ∀ {w t z} {x y : El (A z) w t} (p : x ≡ y) →
      cong fst (cong (λ a → _,_ {A = Z} {B = λ z → El (A z) w t} z a) p) ≡ refl
    stays refl = refl

  aligned : (K : ∀ z → Kan (A z)) (h : Compatible) → Aligned (solve K (straighten h))
  over (aligned K h) w t = refl
  cap (aligned K h) w = trans (project {w} {start r w}
    (same (K start-tag (parts (straighten h))) w) (bottom (straighten h) w)) (projects-cap h w)
  wall (aligned K h) w t p = trans (project {w} {t}
    (on-wall (K start-tag (parts (straighten h))) w t p) (sides (straighten h) w t p))
    (projects-wall h w t p)
  step (aligned K h) {v = v} f {t} {u} e =
    stays {v} {u} {start-tag} (natural (K start-tag (parts (straighten h))) f {t} e)

module Cubes (R : Rules) {V} (eq : Decide V) where
  open Derived R using (funext)
  open Display R eq using (Place; read; follow; rename; object; fibre; Move; module Base;
                           module With; module Across)
  open Model R eq using (Env; Query)

  module For {X i} (A : Type (Place X) i) where
    C = forget A
    line = object C
    move-at : Move C
    move-at α s t n z h = point A (α , t) z
    coe : Transport line
    coe = Represent.Steps.transport R eq C move-at

    cross : ∀ w x → travel coe (input w (end false) x) (end true) ≡
      (fst x , λ ρ → point A (read w (end true) ρ) (fst x))
    cross w x = Represent.Steps.computes R eq C move-at w (end false) (end true) x

    module Fill {r φ} (b : Tube line r φ) where
      module Law = Boundary R (fibre C) b using (Coherent; module Along)
      open Law public using (Coherent)
      open With.Problem C move-at b public using (Common; solve; necessary; from-paths)
      aligned : ∀ d → Result.Aligned (fibre C) b (from-paths d)
      aligned d = Result.aligned (fibre C) b (With.AtTag.kan C move-at) (Law.Along.compatible d)

    module Again {Y} (δ : X → Dim Y) where
      A′ = P.pull (rename δ) A
      module F = Across δ C move-at using (conversion; module Tubes; module Recompute)
      open F public using (conversion; module Tubes)
      module Rebuild {r φ} (b : Tube line r φ) (d : Fill.Coherent b) =
        F.Recompute b d using (substitute; new-wall)

      -- The operation on the target type is recomputed using
      -- the defaults of A′, independently of the incoming entry.
      default-at : Base.pull-move δ C move-at ≡
        (λ α s t n z g → point A′ (α , t) z)
      default-at = refl

  module Universe {X} (i : Level) where
    open For (U (Place X) i) public using (line; coe; module Fill; module Again)
    classify : (A : Type (Place X) i) → ∀ w t → El line w t
    classify A w t = P.pull (read w t) A

    computes : ∀ A w t → P.El (classify A w t) ≡ El (For.line A) w t
    computes A w t = refl

    moves : ∀ A {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u) →
      res line f {t} e (classify A w t) ≡ classify A v u
    moves A f {t} e = cong (fst A ,_) (funext λ ρ → at (follow f {t} e ρ))
      where
        at : ∀ {a b} (p : a ≡ b) → subst (λ _ → fst A → Pointed i) p (snd A a) ≡ snd A b
        at refl = refl

    stable : ∀ {Y} (δ : X → Dim Y) A w t →
      apply (Again.conversion δ) w {t} refl (classify A (pull δ w) t) ≡
      P.pull (rename δ ∘ read w t) A
    stable δ A w t = cong (fst A ,_) (funext λ ρ →
      at (Base.at-place δ (forget (U _ i)) w t ρ))
      where
        at : ∀ {a b} (p : a ≡ b) → subst (λ _ → fst A → Pointed i) p (snd A a) ≡ snd A b
        at refl = refl

  module Program {X i j} (A : Type (Place X) i) (D : Family A j)
                 (S : Signature) (s : IsSet (Command S)) where
    open P.Runtime R S s using (arrow)
    F = arrow A D
    open For F public using (line; coe; module Fill; module Again)
    open Products.Domain.Over.Application R eq (forget A) (data-at A D) S s public using
      (functions; returns; call; natural-call; apply-fill; module Local)
    computes : line ≡ functions
    computes = refl
    module Apply {Y} (δ : X → Dim Y) = Products.Across R eq δ (forget A) (data-at A D)
      S s using (rebuild; module Local)

    -- Includes the universe classifier, not just the value line.
    code = Universe.classify (i ⊔ j) F
    decode = Universe.computes (i ⊔ j) F
    substitute-code : ∀ {Y} (δ : X → Dim Y) w t →
      apply (Universe.Again.conversion (i ⊔ j) δ) w {t} refl (code (pull δ w) t) ≡
      P.pull (rename δ ∘ read w t) F
    substitute-code δ = Universe.stable (i ⊔ j) δ F
