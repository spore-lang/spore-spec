{-# OPTIONS --safe --without-K #-}

-- Turn the filling name into a parameter. Coercion on the variable
-- gives a section of specialization. Thus homogeneous filling in
-- one more parameter suffices even for a varying Cartesian line.
module Cartesian.Homogeneous where

open import Foundation
open import Cartesian.Faces using (var; bound; embed; act-dim)
open import Cartesian.Uniform
open import Cartesian.Kripke using (module Category; AtDim; at-dim; _∙_; arrow; hit; one)
open import Cartesian.Context using (Point; point; cube; target; arg; Step; step; value; Hits; map-w; aim;
                                     Transport; travel; returns; across; module FromCoe)
open import Cartesian.Presentation using (Map; at; carries; module Retract; module Maps)
open import PathRules using (Rules)

module Cube (R : Rules) {X i} (A : Line X i) where
  open Category R using (module Under; raise; forget-fresh; fresh-round)
  private
    variable
      w v z : World X

  axis : (w : World X) → Coord (fresh w)
  axis w = var (bound tt)

  act : ∀ {t u} → AtDim {w = w} {v} t u → El A w t → El A v u
  act f = res A (arrow f) (hit f)

  along : ∀ {w v : World X} → w ⇒ v → AtDim {w = fresh w} {fresh v} (axis w) (axis v)
  along f = at-dim (Under.lift-map f) refl

  frozen : Line X i
  El frozen w _ = El A (fresh w) (axis w)
  res frozen f _ = act (along f)

  read : ∀ (w : World X) t → AtDim {w = fresh w} {w} (axis w) t
  read w t = at-dim (use t) refl

  module Lawful (law : Laws A) where
    compose : ∀ {r t u} (f : AtDim {w = w} {v} r t) (g : AtDim {w = v} {z} t u) x →
              act g (act f x) ≡ act (f ∙ g) x
    compose f g x = comp law (arrow f) (arrow g) (hit f) (hit g) x

    select : Map frozen A
    at select w t = act (read w t)
    carries select {w} {v} f {t} {u} e x =
      let g = at-dim {t = t} f e
      in trans (compose (read w t) g x) (trans
           (cong (λ a → act a x) (Under.commute f {t} e))
           (sym (compose (along f) (read v u) x)))

    record Extension : Set (lsuc i) where
      field
        save : Map A frozen
        round : ∀ w t x → at select w t (at save w t x) ≡ x
      module Transfer = Retract save select round
      whole : Kan frozen → Kan A
      whole = Transfer.transfer

      coe : (a : Point A) (t : Coord (cube a)) → El A (cube a) t
      coe a t = at select (cube a) t (at save (cube a) (target a) (arg a))

      private
        same-at : ∀ a → coe a (target a) ≡ arg a
        same-at a = round (cube a) (target a) (arg a)

        natural-at : ∀ {a b} (f : Step a b) {t u} (e : Hits f t u) →
                     res A (map-w f) e (coe a t) ≡ coe b u
        natural-at {a} {b} f {t} {u} e =
          trans (carries select (map-w f) {t} e (at save (cube a) (target a) (arg a)))
            (cong (at select (cube b) u)
              (trans (carries save (map-w f) (aim f) (arg a))
                (cong (at save (cube b) (target b)) (value f))))

      transport : Transport A
      transport = FromCoe.aligned coe same-at natural-at

    open Extension public using (save; round)

    module Given (D : Transport A) where
      lift : ∀ (w : World X) t → El A w t → Point A
      lift w t x = point (fresh w) (embed t) (act (raise w t) x)

      private
        up : (f : w ⇒ v) → ∀ {t u} (e : act-dim (ren f) t ≡ u) x →
          Step (lift w t x) (lift v u (res A f {t} e x))
        up {w} {v} f {t} {u} e x = step (Under.lift-map f) (hit (Under.over f {t} e))
          (trans (compose (raise w t) (Under.over f {t} e) x)
            (trans (cong (λ a → act a x) (Under.weaken f {t} e))
              (sym (compose (at-dim {t = t} f e) (raise v u) x))))

        down : ∀ w t x → Step (lift w t x) (point w t x)
        down w t x = step (use t) (hit (forget-fresh w t t))
          (trans (compose (raise w t) (forget-fresh w t t) x)
            (trans (cong (λ a → act a x) (fresh-round w t t)) (unit law w t x)))

      extension : Extension
      at (save extension) w t x = travel D (lift w t x) (axis w)
      carries (save extension) {w} f {t} e x = across D (up f {t} e x) {axis w} refl
      round extension w t x = trans (across D (down w t x) {axis w} refl) (returns D (point w t x))

      whole : Kan frozen → Kan A
      whole = Extension.whole extension

      -- Reuse the same section under any change of names. The
      -- homogeneous input can be a separately supplied matching
      -- tube. Only its answers must be stable.
      module Reindex {Y} (δ : X → Cartesian.Faces.Dim Y) where
        open Cartesian.Presentation using (restrict-map)
        p = save extension
        q = select
        p′ = restrict-map δ p
        q′ = restrict-map δ q
        round′ = λ w → round extension (pull δ w)
        module Target = Retract p′ q′ round′

        module Square = Maps p p′ (restriction δ A) (restriction δ frozen)
          (λ { w refl x → refl }) using (match; module Return)
        module Result = Square.Return q q′ (round extension) round′
          (λ { w refl x → refl }) using (preserves)

        stable : ∀ {K : Kan frozen} {H : Kan (reindex δ frozen)} →
          Preserves (restriction δ frozen) K H →
          Preserves (restriction δ A) (whole K) (Target.transfer H)
        stable {K} {H} = Result.preserves {K} {H}
