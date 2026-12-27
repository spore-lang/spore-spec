{-# OPTIONS --safe --without-K #-}

-- Change the representation of a line, including its entire tube.
module Cartesian.Presentation where

open import Foundation
open import Cartesian.Uniform as Uniform hiding (back)
open import Cartesian.Faces using (act-dim)
open import Cartesian.Filling using (Box)
open import Cartesian.Higher using (Iso; encode; decode; back; forth)
open Box

private
  variable
    X Y : Set
    i j k l : Level
    A : Line X i
    B : Line X j

record Map {X i j} (A : Line X i) (B : Line X j) : Set (lsuc (i ⊔ j)) where
  field
    at : ∀ w t → El A w t → El B w t
    carries : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u) x →
              res B f e (at w t x) ≡ at v u (res A f e x)

  tube : ∀ {r φ} → Tube A r φ → Tube B r φ
  cap (box (tube {r} b) w) = at w (start r w) (cap (box b w))
  wall (box (tube b) w) t p = at w t (wall (box b w) t p)
  attach (box (tube b) w) p = cong (at w _) (attach (box b w) p)
  agree (box (tube b) w) t p q = cong (at w t) (agree (box b w) t p q)
  base-res (tube {r} b) {w} {v} f =
    trans (carries f (at-source f r) _) (cong (at v _) (base-res b f))
  wall-res (tube b) {w} {v} f {t} {u} e p q =
    trans (carries f {t} e _) (cong (at v u) (wall-res b f e p q))
  send : ∀ {r φ} (b : Tube A r φ) → Filler b → Filler (tube b)
  fill (send b d) w t = at w t (fill d w t)
  same (send b d) w = cong (at w _) (same d w)
  on-wall (send b d) w t h = cong (at w t) (on-wall d w t h)
  natural (send b d) {w} {v} f {t} {u} e = trans (carries f {t} e (fill d w t))
    (cong (at v u) (natural d f e))
open Map public

module Retract {X i j} {A : Line X i} {B : Line X j}
               (put : Map A B) (get : Map B A) (round : ∀ w t x → at get w t (at put w t x) ≡ x) where
  lower : ∀ {r φ} (b : Tube A r φ) → Filler (tube put b) → Filler b
  fill (lower b d) w t = at get w t (fill d w t)
  same (lower b d) w = trans (cong (at get w _) (same d w)) (round w _ _)
  on-wall (lower b d) w t p = trans (cong (at get w t) (on-wall d w t p)) (round w t _)
  natural (lower b d) {w} {v} f {t} {u} e =
    trans (carries get f {t} e _) (cong (at get v u) (natural d f e))

  transfer : Kan B → Kan A
  transfer K b = lower b (K (tube put b))

record Equivalent {X i j} (A : Line X i) (B : Line X j) : Set (lsuc (i ⊔ j)) where
  field
    cells : ∀ w t → Iso (El A w t) (El B w t)
    commuting : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u) x →
                encode (cells v u) (res A f e x) ≡ res B f e (encode (cells w t) x)

  put : Map A B
  at put w t = encode (cells w t)
  carries put f {t} e x = sym (commuting f {t} e x)

  get : Map B A
  at get w t = decode (cells w t)
  carries get {w} {v} f {t} {u} e y =
    let p = cells w t
        q = cells v u
    in trans (sym (back q _)) (cong (decode q)
      (trans (commuting f {t} e (decode p y)) (cong (res B f {t} e) (forth p y))))

  reflect : ∀ w t {x y} → at put w t x ≡ at put w t y → x ≡ y
  reflect w t {x} {y} p = trans (sym (back (cells w t) x))
    (trans (cong (at get w t) p) (back (cells w t) y))

  laws-from : Laws B → Laws A
  unit (laws-from L) w t x = reflect w t (trans (commuting (keep w) {t} (id-dim t) x)
    (unit L w t (at put w t x)))
  comp (laws-from L) {w} {v} {z} f g {t} {u} {h} p q x = reflect z h
    (trans (commuting g {u} q (res A f {t} p x))
      (trans (cong (res B g {u} q) (commuting f {t} p x))
        (trans (comp L f g {t} p q (at put w t x))
          (sym (commuting (chain f g) {t} (join-coord f g {t} p q) x)))))

  module From = Retract put get (λ w t → back (cells w t))
  module To = Retract get put (λ w t → forth (cells w t))
open Equivalent public

-- Restrict an entire retract, without rebuilding either
-- representation or choosing new comparison paths.
restrict-map : (δ : X → Cartesian.Faces.Dim Y) → Map A B →
               Map (reindex δ A) (reindex δ B)
at (restrict-map δ f) w t = at f (pull δ w) t
carries (restrict-map δ f) g {t} e x = carries f (pull-map δ g) {t} e x

-- Moving a boundary through any pair of commuting maps.
module Maps {X Y i j k l} {A : Line X i} {B : Line X j} {C : Line Y k} {D : Line Y l}
            (P : Map A B) (Q : Map C D) {d : Index X Y} (u : Change d A C) (v : Change d B D)
            (commute : ∀ w {t s} (e : link d w t s) x →
              apply v w e (at P (Uniform.back d w) t x) ≡ at Q w s (apply u w e x)) where
  match : ∀ {r φ} {b : Tube A r φ} {c} → Matches u b c → Matches v (tube P b) (tube Q c)
  caps (match {r} m) w = trans (commute w (source d r w) _) (cong (at Q w _) (caps m w))
  walls (match m) w e p q = trans (commute w e _) (cong (at Q w _) (walls m w e p q))

  module Return (f : Map B A) (g : Map D C)
      (p : ∀ w t x → at f w t (at P w t x) ≡ x) (q : ∀ w t x → at g w t (at Q w t x) ≡ x)
      (read : ∀ w {t s} (e : link d w t s) x →
        apply u w e (at f (Uniform.back d w) t x) ≡ at g w s (apply v w e x)) where
    module L = Retract P f p
    module N = Retract Q g q

    preserves : ∀ {K : Kan B} {H : Kan D} → Preserves v K H →
                Preserves u (L.transfer K) (N.transfer H)
    preserves {K} stable {b = b} m w {t} e =
      trans (read w e (fill (K (tube P b)) (Uniform.back d w) t))
            (cong (at g w _) (stable (match m) w e))

-- In a commuting square, stability transfers across the two
-- vertical equivalences, including for independently supplied boxes.
module SquareOf {X Y i j k l} {A : Line X i} {B : Line X j} {C : Line Y k} {D : Line Y l}
                (P : Equivalent A B) (Q : Equivalent C D)
                {d : Index X Y} (u : Change d A C) (v : Change d B D)
                (commute : ∀ w {t s} (e : link d w t s) x →
                  apply v w e (at (put P) (Uniform.back d w) t x) ≡ at (put Q) w s (apply u w e x))
                where
  open Maps (put P) (put Q) u v commute public using (match)

  filled : ∀ {r φ} {b : Tube A r φ} {c : Tube C (coord d r) (extent d φ)}
    (x : Filler (tube (put P) b)) (y : Filler (tube (put Q) c)) →
    (∀ w {t s} (e : link d w t s) → apply v w e (fill x (Uniform.back d w) t) ≡ fill y w s) →
    ∀ w {t s} (e : link d w t s) →
    apply u w e (fill (From.lower P b x) (Uniform.back d w) t) ≡ fill (From.lower Q c y) w s
  filled x y compare w {t} {s} e =
    let p = cells P (Uniform.back d w) t
        q = cells Q w s
        z = fill x (Uniform.back d w) t
    in trans (sym (back q _)) (cong (decode q)
      (trans (sym (commute w e (decode p z)))
        (trans (cong (apply v w e) (forth p z)) (compare w e))))

  preserves : ∀ {K : Kan B} {L : Kan D} → Preserves v K L → Preserves u (From.transfer P K) (From.transfer Q L)
  preserves {K} {L} stable {b = b} {c} m =
    filled {b = b} {c} (K (tube (put P) b)) (L (tube (put Q) c)) (stable (match m))
