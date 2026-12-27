{-# OPTIONS --safe --without-K #-}

-- A family of Cartesian lines over a higher cube. At each valuation
-- take the actual local line. The external restriction may lose
-- information and is never inverted by the representation.
module Cartesian.Varying where

open import Foundation
open import Cartesian.Faces using (Dim; act-dim)
open import Cartesian.Uniform
open import Cartesian.FamilySpace using (module Space)
open import Cartesian.Singular using (module Cubes; module Orders)
open import Cartesian.Higher using (Iso; iso)
open import Cartesian.Presentation using (Equivalent; cells; commuting; put; get; at; tube; send;
                                          laws-from; reflect; module From; module To; module SquareOf)
open import PathRules using (Rules; module Derived)

private
  variable
    X Y : Set
    i j : Level

module Model (R : Rules) {k} (I : Set k) (ends : Bool → I) (shrink : ∀ s → ends false ≡ s)
             (Z : Set) where
  open Derived R using (funext)
  open Cubes R I ends shrink using (Shape; specialize; origin; contract)
  open Space R I ends shrink using (Context; local; change; path; center; module Family)
  Θ = Context Z

  -- The same ambient parameter cube is retained under an
  -- arbitrary number of substitutions, including diagonals.
  Position : Set → Set (lsuc lzero ⊔ k)
  Position X = (w : World X) → Coord w → Shape (Names w) → Θ

  ambient : Position Z
  ambient = local

  over : (X → Dim Y) → Position X → Position Y
  over δ p w = p (pull δ w)

  module AtSpace {i} (U : Θ → Set i) = Family U

  -- A map of parameter-dependent sets commutes with all the
  -- canonical transports, regardless of its action in a fibre.
  pass : ∀ {U : Θ → Set i} {V : Θ → Set j} (g : ∀ a → U a → V a) {a b} x →
         AtSpace.move-to V {a} {b} (g a x) ≡ g b (AtSpace.move-to U x)
  pass {U = U} {V} g {a} {b} = along (path a b)
    where
      along : ∀ {a b} (e : a ≡ b) x → subst V e (g a x) ≡ g b (subst U e x)
      along refl x = refl

  module LineAt {X i} (P : Position X) (A : Θ → Line X i) where
    Cell : ∀ w → Coord w → Θ → Set i
    Cell w t a = El (A a) w t
    module F w t = AtSpace (Cell w t)

    object : Line X (k ⊔ i)
    El object w t = ∀ p → Cell w t (P w t p)
    res object {w} {v} f {t} {u} e g p =
      res (A (P v u p)) f {t} e (F.move-to w t (g (specialize (ren f) p)))

    -- Choose a point only for computing the filler. The actual
    -- line, its restrictions and its arguments do not depend on it.
    module AtPoint (a : Θ) where
      read : ∀ w t → El object w t → Cell w t a
      read w t g = F.move-to w t (g origin)

      any : ∀ w t (g : El object w t) (p q : Shape (Names w)) →
            F.move-to w t (g p) ≡ g q
      any w t g p q = by (trans (sym (contract p)) (contract q))
        where
          by : ∀ {q} → p ≡ q → F.move-to w t (g p) ≡ g q
          by refl = F.stays w t (g p)

      read-at : ∀ w t (g : El object w t) p →
                F.move-to w t (g p) ≡ read w t g
      read-at w t g p = trans (sym (F.twice w t (P w t origin) (g p)))
        (cong (F.move-to w t) (any w t g p origin))

      rep : Equivalent object (A a)
      cells rep w t = iso (read w t) (λ x p → F.move-to w t x)
        (λ g → funext λ p → trans (F.twice w t a (g origin)) (any w t g origin p))
        (λ x → trans (F.twice w t (P w t origin) x) (F.stays w t x))
      commuting rep {w} {v} f {t} {u} e g =
        let q = specialize (ren f) origin
            z = P v u origin
        in trans (pass {U = Cell w t} {Cell v u} (λ θ → res (A θ) f {t} e) {z} {a}
                  (F.move-to w t (g q)))
             (cong (res (A a) f {t} e) (trans (F.twice w t z (g q)) (read-at w t g q)))
      module Higher w t = Orders (cells rep w t)

      laws : Laws (A a) → Laws object
      laws = laws-from rep
      whole : Kan (A a) → Kan object
      whole = From.transfer rep
      recover : Kan object → Kan (A a)
      recover = To.transfer rep

      module Problem {r φ} (b : Tube object r φ) where
        fixed-tube = tube (put rep) b
        solve : Filler fixed-tube → Filler b
        solve = From.lower rep b
        realize : Filler b → Filler fixed-tube
        realize = send (put rep) b

    -- For an ordinary Kan structure at every parameter the
    -- choice of point does not affect the resulting values.
    independent : ∀ (K : ∀ a → Kan (A a)) a b {r φ} (u : Tube object r φ) w t →
      fill (AtPoint.whole a (K a) u) w t ≡ fill (AtPoint.whole b (K b) u) w t
    independent K a b u w t = cong (λ c → fill (AtPoint.whole c (K c) u) w t) (path a b)

  module Across {X Y i j} (P : Position X) (Q : Position Y)
                (A : Θ → Line X i) (B : Θ → Line Y j)
                (δ : X → Dim Y) (h : ∀ a → Change (sub δ) (A a) (B a)) where
    module L = LineAt P A
    module N = LineAt Q B

    conversion : Change (sub δ) L.object N.object
    apply conversion w {t} refl g p =
      apply (h (Q w t p)) w {t} refl (L.F.move-to (pull δ w) t (g p))

    module AtPoint (a : Θ) where
      module Old = L.AtPoint a
      module New = N.AtPoint a

      square : ∀ w {t u} (e : t ≡ u) g →
        apply (h a) w e (Old.read (pull δ w) t g) ≡ New.read w u (apply conversion w e g)
      square w {t} refl g =
        let v = pull δ w
            z = Q w t origin
        in sym (trans (pass {U = L.Cell v t} {N.Cell w t} (λ c → apply (h c) w {t} refl)
                            {z} {a} (L.F.move-to v t (g origin)))
                      (cong (apply (h a) w {t} refl) (L.F.twice v t z (g origin))))

      module S = SquareOf Old.rep New.rep conversion (h a) square
      open S public using (match; filled)
      preserves : ∀ {K : Kan (A a)} {H : Kan (B a)} → Preserves (h a) K H →
                  Preserves conversion (Old.whole K) (New.whole H)
      preserves {K} {H} = S.preserves {K} {H}

      module Natural
        (commute : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u) x →
          res (B a) f {t} e (apply (h a) w {t} refl x) ≡
          apply (h a) v {u} refl (res (A a) (pull-map δ f) {t} e x)) where

        natural-change : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u) x →
          res N.object f {t} e (apply conversion w {t} refl x) ≡
          apply conversion v {u} refl (res L.object (pull-map δ f) {t} e x)
        natural-change {w} {v} f {t} {u} e x = reflect New.rep v u
          (trans (commuting New.rep f {t} e (apply conversion w {t} refl x))
            (trans (cong (res (B a) f {t} e) (sym (square w {t} refl x)))
              (trans (commute f {t} e (Old.read (pull δ w) t x))
                (trans (cong (apply (h a) v {u} refl) (sym (commuting Old.rep (pull-map δ f) {t} e x)))
                       (square v {u} refl (res L.object (pull-map δ f) {t} e x))))))

        module Tubes = ChangeTube δ conversion natural-change
