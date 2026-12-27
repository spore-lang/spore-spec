{-# OPTIONS --safe --without-K #-}

-- A shared higher type and a colour per probe. The raw notion of
-- Tube supplies separate comparisons, without a cocycle. Four walls
-- can use these comparisons to hide an odd change of colours.
module Cartesian.Palette where

open import Foundation
open import Cartesian.Faces using (end; act-assoc; _·_)
open import Cartesian.Anchored using (Joint)
open import Cartesian.FourEdges using (module Probe)
open Probe ⊤ public using (Query; snap; boundary)
open Probe ⊤ using (tables; module Pattern; module Read)
open import Cartesian.Uniform
open import Cartesian.Filling using (Box)
open import Cartesian.ProbeSpace using (module Probes)
open import Cartesian.ProbeTypes using (module Model)
open import Cartesian.Cocycle using (module Boundary)
open import Cartesian.Bundle using (module Sum)
open import Cartesian.Presentation using (Equivalent; cells; commuting; module From; Map; carries; tube)
open import Cartesian.Higher using (iso)
open import PathRules using (Rules; module Derived)
open Box

fixed-colour : Set → Line Bool lzero
El (fixed-colour Y) w _ = Query w → ⊤ ⊎ Y
res (fixed-colour Y) f e g ρ = g (ρ · ren f)

module Shared = Sum fixed-colour
colours = Shared.total

-- Even a higher fixed choice has the full Kan operation.
module Fixed (R : Rules) (Y : Set) where
  module P = Probes R {⊤} (λ _ _ → yes refl) using (Env; sub-probe; module Family)
  module F = P.Family {Bool} (λ _ → ⊤ ⊎ Y) using (line; whole)
  rep : Equivalent (fixed-colour Y) F.line
  cells rep w t = iso id id (λ _ → refl) (λ _ → refl)
  commuting rep f e g = Derived.funext R λ ρ → constant (P.sub-probe f ρ) (g (ρ · ren f))
    where
      constant : ∀ {a b : P.Env Bool} (p : a ≡ b) x → x ≡ subst (λ _ → ⊤ ⊎ Y) p x
      constant refl x = refl

  whole : Kan (fixed-colour Y)
  whole = From.transfer rep F.whole

module Example (R : Rules) (twist : Bool ≡ Bool) (flips : cast twist true ≡ false) where
  open Derived R using (funext)
  laws : Laws colours
  unit laws w t (Y , g) = cong (Y ,_) (funext λ ρ → refl)
  comp laws f g p q (Y , h) = cong (Y ,_) (funext λ ρ →
    cong h (funext λ i → sym (act-assoc ρ (ren g) (ren f i))))

  turn : _≡_ {A = Joint (⊤ ⊎_) (⊤ ⊎_)} (Bool , inl tt , inr true) (Bool , inl tt , inr false)
  turn = trans (change twist true) (cong (λ x → Bool , inl tt , inr x) flips)
    where
      change : ∀ {X Y : Set} (p : X ≡ Y) x →
        _≡_ {A = Joint (⊤ ⊎_) (⊤ ⊎_)} (X , inl tt , inr x) (Y , inl tt , inr (cast p x))
      change refl x = refl

  open Pattern R (⊤ ⊎_) Bool id turn public using (input; row; snapped-row)

  -- Any pointwise account of the colours that distinguishes
  -- the two Boolean marks has the same obstruction.
  module Detect {i j} {W : Set j} (write : Set → W) (V : W → Set i) (see : ∀ Y → ⊤ ⊎ Y → V (write Y))
                (different : ¬ (see Bool (inr false) ≡ see Bool (inr true))) where
    target : Line Bool (j ⊔ i)
    target = tables V

    tag : Map colours target
    Map.at tag w t (Y , h) = write Y , see Y ∘ h
    carries tag f e x = refl

    module Obstruction (d : Filler (tube tag input)) where
      impossible : ⊥
      impossible = different (Read.force R V (tube tag input) d (write Bool)
        (see Bool (inr false)) (see Bool (inr true)) refl refl refl refl)

    module TestMap {k} {A : Line Bool k} (put : Map colours A) (get : Map A target)
                   (round : ∀ w t Y g → Map.at get w t (Map.at put w t (Y , g)) ≡
                     (write Y , λ ρ → see Y (g (snap ρ)))) where
      refute : Filler (tube put input) → ⊥
      refute d = Obstruction.impossible convert
        where
          a = Map.send get (tube put input) d
          convert : Filler (tube tag input)
          fill convert = fill a
          same convert w = trans (same a w) (round w (end false) Bool (λ _ → inl tt))
          on-wall convert w t p = trans (on-wall a w t p)
            (trans (round w t Bool (snd (row w t p))) (cong (write Bool ,_)
              (funext λ ρ → cong (see Bool) (snapped-row w t p ρ))))
          natural convert = natural a

      no-fill : ¬ Kan A
      no-fill K = refute (K (tube put input))

  private
    unequal : ¬ (_≡_ {A = ⊤ ⊎ Bool} (inr false) (inr true))
    unequal ()

    module Direct = Detect id (⊤ ⊎_) (λ _ → id) unequal
    direct : Map colours Direct.target
    direct = Direct.tag

    -- Reuse the original input. The comparison paths chosen
    -- by the functorial image need not be definitionally equal.
    compare : Filler input → Filler (tube direct input)
    fill (compare d) = fill d
    same (compare d) = same d
    on-wall (compare d) = on-wall d
    natural (compare d) = natural d

  no-kan : ¬ Kan colours
  no-kan K = Direct.Obstruction.impossible (compare (K input))

  no-common : ¬ Shared.Boundary.Common input
  no-common a = Direct.Obstruction.impossible (compare (Shared.Boundary.solve input (Fixed.whole R) a))

  module Test = Boundary R fixed-colour input
  no-cocycle : ¬ Test.Coherent
  no-cocycle d = no-common (Test.Along.common d)

  -- The very same obstruction occurs in the classifier. A mark
  -- becomes a singleton family, and a blank the empty family.
  predicate : ∀ Y → ⊤ ⊎ Y → Y → Set
  predicate Y (inl _) _ = ⊥
  predicate Y (inr y) x = y ≡ x

  disjoint : ¬ (predicate Bool (inr false) ≡ predicate Bool (inr true))
  disjoint e = absurd (subst (λ P → P false) e refl)
    where
      absurd : true ≡ false → ⊥
      absurd ()

  module Code = Detect id (λ Y → Y → Set) predicate disjoint
  module P = Model R {⊤} (λ _ _ → yes refl) using (Env; Query; sub-probe; module Classifier)
  module Classifier = P.Classifier {Bool} lzero using (module Type)

  rep : Equivalent Code.target Classifier.Type.object
  cells rep w t = iso id id (λ _ → refl) (λ _ → refl)
  commuting rep f e (Y , k) = cong (Y ,_) (funext λ ρ →
    constant (P.sub-probe f ρ) (k (ρ · ren f)))
    where
      constant : ∀ {a b : P.Env Bool} (p : a ≡ b) x → x ≡ subst (λ _ → Y → Set) p x
      constant refl x = refl

  no-universe : ¬ Kan Classifier.Type.object
  no-universe K = Code.Obstruction.impossible (From.transfer rep K (tube Code.tag input))
