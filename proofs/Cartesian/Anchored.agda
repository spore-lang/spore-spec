{-# OPTIONS --safe --without-K #-}

-- If transport fixes a chosen value in a fibre, does it fix
-- every value in that fibre? The base itself may have arbitrarily
-- many higher cells. Keeping two readings in one dependent pair
-- lets us use this condition without choosing a transport functor.
module Cartesian.Anchored where

open import Foundation
open import Cartesian.Faces using (act-dim; var; bound)
open import Cartesian.Uniform
open import Cartesian.Filling using (Box)
open import Cartesian.Kripke using (module Category; AtDim; arrow; hit; at-dim; _∙_)
open import Cartesian.Bundle using (module Sum)
open import PathRules using (Rules)
open Box

private
  variable
    i j k : Level
    Z : Set i

Joint : (P : Z → Set j) (Q : Z → Set k) → Set _
Joint {Z = Z} P Q = Σ Z λ z → P z × Q z

Separates : (P : Z → Set j) (Q : Z → Set k) → Set _
Separates {Z = Z} P Q = ∀ z (u : P z) (x y : Q z) →
                        _≡_ {A = Joint P Q} (z , u , x) (z , u , y) → x ≡ y

-- One distinguished reading can determine the tag up to a
-- specified path. Transport the other reading along that path.
pointed : ∀ {Z : Set i} {P : Z → Set j} {Q : Z → Set k} (a : Z) →
          (∀ z → P z → z ≡ a) → Separates P Q
pointed {P = P} {Q} a anchor z u x y e = cancel (anchor z u) (cong read e)
  where
    read : Joint P Q → Q a
    read (w , v , f) = subst Q (anchor w v) f
    cancel : ∀ {w} (p : z ≡ w) → subst Q p x ≡ subst Q p y → x ≡ y
    cancel refl h = h

-- The descriptive version and the joint-pair version are equivalent.
Fixes : (P : Z → Set j) (Q : Z → Set k) → Set _
Fixes {Z = Z} P Q = ∀ z (p : z ≡ z) (u : P z) → subst P p u ≡ u → ∀ x → subst Q p x ≡ x

module Criterion {i j k} {Z : Set i} (P : Z → Set j) (Q : Z → Set k) where
  private
    pack : ∀ {a b} (p : a ≡ b) (u : P a) (v : P b) (x : Q a) →
           subst P p u ≡ v → _≡_ {A = Joint P Q} (a , u , x) (b , v , subst Q p x)
    pack refl u .u x refl = refl

  fixes : Separates P Q → Fixes P Q
  fixes s z p u e x = sym (s z u x _ (pack p u u x e))

  separates : Fixes P Q → Separates P Q
  separates f z u x y e = trans (sym (f z (cong fst e) u (fst (unpack e)) x)) (snd (unpack e))
    where
      unpack : ∀ {v : Joint P Q} (p : (z , u , x) ≡ v) →
        (subst P (cong fst p) u ≡ fst (snd v)) × (subst Q (cong fst p) x ≡ snd (snd v))
      unpack refl = refl , refl

private
  choose : ∀ {Z : Set i} {P : Z → Set j} {Q : Z → Set k} (g : ∀ z → P z → Q z)
    (x : Σ Z P) (y : Σ Z Q) → (fst x , g (fst x) (snd x)) ≡ y →
    Σ (P (fst y)) λ p → ((fst y , p) ≡ x) × (g (fst y) p ≡ snd y)
  choose g x _ refl = snd x , refl , refl

same-line : ∀ {X i} (A : Line X i) → Change fixed A A
apply (same-line A) w refl x = x

module Bundle (R : Rules) {X i j} {Z : Set i} (A : Z → Line X j) (law : ∀ z → Laws (A z)) where
  module S = Sum A
  open Category R using (under-cap; along-cap; module Under)
  Fibre : ∀ w → Coord w → Z → Set j
  Fibre w t z = El (A z) w t

  Condition = ∀ w t u → Separates (Fibre w t) (Fibre w u)

  module Given {r φ} (b : Tube S.total r φ) where
    module B = S.Boundary b
    open B using (axis)
    z = B.start-tag
    L = A z
    private
      variable
        w v : World X
      at : ∀ {s t} → AtDim {w = w} {v} s t → El L w s → El L v t
      at f = res L (arrow f) (hit f)

    low : ∀ w → El L w (start r w)
    low w = at (under-cap r w) (snd (cap (box b generic)))

    low-square : (f : w ⇒ v) → res L f (at-source f r) (low w) ≡ low v
    low-square {w} f = trans
      (comp (law z) (to w) f (at-source (to w) r) (at-source f r) (snd (cap (box b generic))))
      (cong (λ m → at m (snd (cap (box b generic)))) (along-cap r f))

    use-at : ∀ w t a → Fibre (fresh w) (axis w) a → Fibre w t a
    use-at w t a = res (A a) (use t) {axis w} refl

    -- Pick one whole wall at the fresh coordinate, based at
    -- the generic cap. The choice must work at every reading t.
    curve : ∀ w h → Σ (Fibre (fresh w) (axis w) z) λ y →
      ((z , y) ≡ wall (box b (fresh w)) (axis w) (extend φ w h)) ×
      (use-at w (start r w) z y ≡ low w)
    curve w h = choose (use-at w (start r w)) _ (z , low w)
      (trans (wall-res b (use (start r w)) {axis w} refl (extend φ w h) h)
        (trans (attach (box b w) h) (sym (base-res b (to w)))))

    high : ∀ w → Side φ w → El L (fresh w) (axis w)
    high w h = fst (curve w h)
    starts : ∀ w h → use-at w (start r w) z (high w h) ≡ low w
    starts w h = snd (snd (curve w h))
    lifted : ∀ w h → (z , high w h) ≡ wall (box b (fresh w)) (axis w) (extend φ w h)
    lifted w h = fst (snd (curve w h))

    private
      up : (f : w ⇒ v) → El L (fresh w) (axis w) → El L (fresh v) (axis v)
      up {w} f = res L (Under.lift-map f) {axis w} refl

      square : (f : w ⇒ v) → ∀ {t u} (e : act-dim (ren f) t ≡ u) g →
        res L f {t} e (use-at w t z g) ≡ use-at v u z (up f g)
      square {w} {v} f {t} {u} e g = trans
        (comp (law z) (use t) f {axis w} refl e g)
        (trans (cong (λ m → at m g) (Under.commute f {t} e))
          (sym (comp (law z) (Under.lift-map f) (use u) {axis w} refl refl g)))

      across : (f : w ⇒ v) → ∀ p q →
        _≡_ {A = El S.total (fresh v) (axis v)} (z , up f (high w p)) (z , high v q)
      across {w} {v} f p q = trans
        (cong (res S.total (Under.lift-map f) {axis w} refl) (lifted w p))
        (trans (wall-res b (Under.lift-map f) {axis w} refl (extend φ w p) (extend φ v q))
               (sym (lifted v q)))

      read-two : ∀ w u → El S.total (fresh w) (axis w) → Joint (Fibre w (start r w)) (Fibre w u)
      read-two w u (a , g) = a , use-at w (start r w) a g , use-at w u a g

    module Solve (s : Condition) where
      side : ∀ w t → Side φ w → El L w t
      side w t p = use-at w t z (high w p)

      natural-side : (f : w ⇒ v) → ∀ {t u} (e : act-dim (ren f) t ≡ u) p q →
        res L f {t} e (side w t p) ≡ side v u q
      natural-side {w} {v} f {t} {u} e p q = trans (square f {t} e (high w p))
        (s v (start r v) u z (low v) (use-at v u z (up f (high w p))) (side v u q)
          (trans (sym (cong (λ a → z , a , use-at v u z (up f (high w p))) start-path))
            (trans (cong (read-two v u) (across f p q))
                   (cong (λ a → z , a , side v u q) (starts v q)))))
        where
          start-path : use-at v (start r v) z (up f (high w p)) ≡ low v
          start-path = trans (sym (square f (at-source f r) (high w p)))
            (trans (cong (res L f (at-source f r)) (starts w p)) (low-square f))

      common : B.Common
      B.tag common = z
      cap (box (B.parts common) w) = low w
      wall (box (B.parts common) w) = side w
      attach (box (B.parts common) w) = starts w
      agree (box (B.parts common) w) t p q =
        trans (sym (unit (law z) w t (side w t p))) (natural-side (keep w) {t} (id-dim t) p q)
      base-res (B.parts common) = low-square
      wall-res (B.parts common) f {t} e = natural-side f {t} e
      B.bottom common w = base-res b (to w)
      B.sides common w t p = trans (cong (res S.total (use t) {axis w} refl) (lifted w p))
        (wall-res b (use t) {axis w} refl (extend φ w p) p)

  whole : Condition → (∀ z → Kan (A z)) → Kan S.total
  whole s K b = S.Boundary.solve b K (Given.Solve.common b s)

  -- Independent choices of a common tag and a boundary give
  -- the same output. Only the fibrewise Kan operation must
  -- respect changes of boundary evidence.
  module Unique (s : Condition) (K : ∀ z → Kan (A z))
    (stable : ∀ z → Preserves (same-line (A z)) (K z) (K z))
    {r φ} (b : Tube S.total r φ) where
    module B = S.Boundary b
    open B using (axis; tag; bottom; sides; parts; solve)
    open Given b using (use-at)

    private
      module Pair (z : Z) (u v : Tube (A z) r φ)
          (at-cap : cap (box u generic) ≡ cap (box v generic))
          (on : ∀ w t p q → _≡_ {A = El S.total w t} (z , wall (box u w) t p) (z , wall (box v w) t q))
          where
        low : ∀ w → cap (box u w) ≡ cap (box v w)
        low w = trans (sym (base-res u (to w))) (trans
          (cong (res (A z) (to w) (at-source (to w) r)) at-cap) (base-res v (to w)))

        joint : ∀ w t → El S.total (fresh w) (axis w) → Joint (Fibre w (start r w)) (Fibre w t)
        joint w t (y , h) = y , use-at w (start r w) y h , use-at w t y h

        read : ∀ (l : Tube (A z) r φ) w t p →
          joint w t (z , wall (box l (fresh w)) (axis w) (extend φ w p)) ≡
          (z , cap (box l w) , wall (box l w) t p)
        read l w t p = cong (z ,_) (cong₂ _,_
          (trans (wall-res l (use (start r w)) {axis w} refl (extend φ w p) p) (attach (box l w) p))
          (wall-res l (use t) {axis w} refl (extend φ w p) p))

        matches : Matches (same-line (A z)) u v
        caps matches = low
        walls matches w {t} refl p q =
          s w (start r w) t z (cap (box u w)) _ _
            (trans (sym (read u w t p)) (trans
              (cong (joint w t) (on (fresh w) (axis w) (extend φ w p) (extend φ w q)))
              (trans (read v w t q) (cong (λ x → z , x , wall (box v w) t q) (sym (low w))))))

      compare : ∀ {z y} (p : z ≡ y) (u : Tube (A z) r φ) (v : Tube (A y) r φ) →
        subst (Fibre generic (start r generic)) p (cap (box u generic)) ≡ cap (box v generic) →
        (∀ w t l h → _≡_ {A = El S.total w t} (z , wall (box u w) t l) (y , wall (box v w) t h)) →
        ∀ w t → _≡_ {A = El S.total w t} (z , fill (K z u) w t) (y , fill (K y v) w t)
      compare {z} refl u v x h w t = cong (z ,_) (stable z (Pair.matches z u v x h) w {t} refl)

      fibre : ∀ {x y : El S.total generic (start r generic)} (p : x ≡ y) →
        subst (Fibre generic (start r generic)) (cong fst p) (snd x) ≡ snd y
      fibre refl = refl

    independent : ∀ p q w t → fill (solve K p) w t ≡ fill (solve K q) w t
    independent p q = compare (cong fst e) (parts p) (parts q) (fibre e)
      (λ w t l h → trans (sides p w t l) (trans (agree (box b w) t l h) (sym (sides q w t h))))
      where
        e = trans (bottom p generic) (sym (bottom q generic))
