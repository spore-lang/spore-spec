{-# OPTIONS --safe --without-K #-}

-- A shared parameter z : Z and arbitrary Cartesian data over z.
-- For raw boxes, descent to one common parameter is necessary and
-- sufficient. The witness talks only about the prescribed boundary.
module Cartesian.Bundle where

open import Foundation
open import Cartesian.Faces using (Dim; var; bound; act-dim)
open import Cartesian.Uniform
open import Cartesian.Filling using (Box)
open import Cartesian.Kripke using (module Category; arrow)
open import Cartesian.Container using (IsSet; SetAt)
open import PathRules using (Rules)
open Box

private
  variable
    X Y : Set
    i j k l : Level

inject : ∀ {Z : Set i} {A : Z → Set j} {z : Z} → SetAt z →
         {x y : A z} → _≡_ {A = Σ Z A} (z , x) (z , y) → x ≡ y
inject {A = A} {z} small {x} e =
  trans (sym (cong (λ p → subst A p x) (small (cong fst e) refl))) (split e)
  where
    split : ∀ {a} (p : (z , x) ≡ a) → subst A (cong fst p) x ≡ snd a
    split refl = refl

module Sum {X i j} {Z : Set i} (A : Z → Line X j) where
  total : Line X (i ⊔ j)
  El total w t = Σ Z λ z → El (A z) w t
  res total f e (z , x) = z , res (A z) f e x

  laws : (∀ z → Laws (A z)) → Laws total
  unit (laws L) w t (z , x) = cong (z ,_) (unit (L z) w t x)
  comp (laws L) f g p q (z , x) = cong (z ,_) (comp (L z) f g p q x)

  module Boundary {r φ} (b : Tube total r φ) where
    record Common : Set (lsuc (i ⊔ j)) where
      field
        tag : Z
        parts : Tube (A tag) r φ
        bottom : ∀ w → (tag , cap (box parts w)) ≡ cap (box b w)
        sides : ∀ w t h → (tag , wall (box parts w) t h) ≡ wall (box b w) t h
    open Common public

    -- Sufficiency uses only the fibre at the common parameter.
    solve : (K : ∀ z → Kan (A z)) → Common → Filler b
    fill (solve K d) w t = tag d , fill (K (tag d) (parts d)) w t
    same (solve K d) w = trans (cong (tag d ,_) (same (K (tag d) (parts d)) w)) (bottom d w)
    on-wall (solve K d) w t p =
      trans (cong (tag d ,_) (on-wall (K (tag d) (parts d)) w t p)) (sides d w t p)
    natural (solve K d) f e = cong (tag d ,_) (natural (K (tag d) (parts d)) f e)

    -- Necessity uses no Kan hypothesis. Restrict the same generic
    -- witness everywhere to retain one coherent choice of tag.
    module Given (R : Rules) (L : ∀ z → Laws (A z)) (d : Filler b) where
      open Category.Generic R X
      top = fill d source-world axis
      module C = AtCell (L (fst top)) (snd top)

      normal : ∀ w t → (fst top , C.cell w t) ≡ fill d w t
      normal w t = natural d (arrow (view w t)) {axis} refl

      necessary : Common
      tag necessary = fst top
      cap (box (parts necessary) w) = C.cell w (start r w)
      wall (box (parts necessary) w) t _ = C.cell w t
      attach (box (parts necessary) w) _ = refl
      agree (box (parts necessary) w) _ _ _ = refl
      base-res (parts necessary) f = C.carries f (at-source f r)
      wall-res (parts necessary) f e _ _ = C.carries f e
      bottom necessary w = trans (normal w (start r w)) (same d w)
      sides necessary w t h = trans (normal w t) (on-wall d w t h)

    start-tag : Z
    start-tag = fst (cap (box b generic))

    -- Canonical paths from the cap at the generic world. On a
    -- side, first visit the source coordinate and then use a fresh
    -- coordinate to connect that source to the requested target.
    cap-tag : ∀ w → start-tag ≡ fst (cap (box b w))
    cap-tag w = cong fst (base-res b (to w))

    side-tag : ∀ w h → start-tag ≡ fst (wall (box b w) (start r w) h)
    side-tag w h = trans (cap-tag w) (sym (cong fst (attach (box b w) h)))

    axis : ∀ (w : World X) → Coord (fresh w)
    axis w = var (bound tt)
    from-new : ∀ w h t → fst (wall (box b (fresh w)) (axis w) (extend φ w h)) ≡
                         fst (wall (box b w) t h)
    from-new w h t = cong fst (wall-res b (use t) {axis w} refl (extend φ w h) h)

    top-tag : ∀ w h → start-tag ≡ fst (wall (box b (fresh w)) (axis w) (extend φ w h))
    top-tag w h = trans (side-tag w h) (sym (from-new w h (start r w)))

    wall-tag : ∀ w t h → start-tag ≡ fst (wall (box b w) t h)
    wall-tag w t h = trans (top-tag w h) (from-new w h t)

    -- Only two-dimensional equations in Z. They specify no
    -- common value, re-labelled boundary or interior data.
    record Compatible : Set (lsuc i) where
      field
        corner : ∀ w h → trans (wall-tag w (start r w) h) (cong fst (attach (box b w) h)) ≡ cap-tag w
        joint : ∀ w t h k → trans (wall-tag w t h) (cong fst (agree (box b w) t h k)) ≡ wall-tag w t k
        lower : ∀ {w v} (f : w ⇒ v) → trans (cap-tag w) (cong fst (base-res b f)) ≡ cap-tag v
        lateral : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u) h k →
          trans (wall-tag w t h) (cong fst (wall-res b f {t} e h k)) ≡ wall-tag v u k
    open Compatible public

    private
      align : ∀ w t (x : El total w t) → start-tag ≡ fst x →
              Σ (El (A start-tag) w t) λ y → (start-tag , y) ≡ x
      align w t (.start-tag , x) refl = x , refl

      projection : ∀ w t (x : El total w t) (p : start-tag ≡ fst x) →
                   cong fst (snd (align w t x p)) ≡ p
      projection w t (.start-tag , x) refl = refl

      follow : ∀ {w v t u} (g : ∀ z → El (A z) w t → El (A z) v u)
        (x : El total w t) (y : El total v u) (p : start-tag ≡ fst x) (q : start-tag ≡ fst y)
        (e : (fst x , g (fst x) (snd x)) ≡ y) → trans p (cong fst e) ≡ q →
        g start-tag (fst (align w t x p)) ≡ fst (align v u y q)
      follow g (.start-tag , x) _ refl .refl refl refl = refl

      low : ∀ w → Σ (El (A start-tag) w (start r w)) λ y → (start-tag , y) ≡ cap (box b w)
      low w = align w (start r w) _ (cap-tag w)
      side : ∀ w t p → Σ (El (A start-tag) w t) λ y → (start-tag , y) ≡ wall (box b w) t p
      side w t p = align w t _ (wall-tag w t p)

    straighten : Compatible → Common
    tag (straighten d) = start-tag
    cap (box (parts (straighten d)) w) = fst (low w)
    wall (box (parts (straighten d)) w) t p = fst (side w t p)
    attach (box (parts (straighten d)) w) p = follow (λ _ → id)
      (wall (box b w) (start r w) p) (cap (box b w)) (wall-tag w _ p) (cap-tag w)
      (attach (box b w) p) (corner d w p)
    agree (box (parts (straighten d)) w) t p q = follow (λ _ → id)
      (wall (box b w) t p) (wall (box b w) t q) (wall-tag w t p) (wall-tag w t q)
      (agree (box b w) t p q) (joint d w t p q)
    base-res (parts (straighten d)) {w} {v} f = follow (λ z → res (A z) f (at-source f r))
      (cap (box b w)) (cap (box b v)) (cap-tag w) (cap-tag v) (base-res b f) (lower d f)
    wall-res (parts (straighten d)) {w} {v} f {t} {u} e p q = follow (λ z → res (A z) f {t} e)
      (wall (box b w) t p) (wall (box b v) u q) (wall-tag w t p) (wall-tag v u q)
      (wall-res b f e p q) (lateral d f e p q)
    bottom (straighten d) w = snd (low w)
    sides (straighten d) w t p = snd (side w t p)

    projects-cap : ∀ d w → cong fst (bottom (straighten d) w) ≡ cap-tag w
    projects-cap d w = projection w (start r w) (cap (box b w)) (cap-tag w)

    projects-wall : ∀ d w t p → cong fst (sides (straighten d) w t p) ≡ wall-tag w t p
    projects-wall d w t p = projection w t (wall (box b w) t p) (wall-tag w t p)

    module Auto (small : SetAt start-tag) where
      compatible : Compatible
      corner compatible w h = small _ _
      joint compatible w t h k = small _ _
      lower compatible f = small _ _
      lateral compatible f e h k = small _ _

      recover : Common
      recover = straighten compatible

  whole : IsSet Z → (∀ z → Kan (A z)) → Kan total
  whole s K b = Boundary.solve b K (Boundary.Auto.recover b s)

  module Fixed (z : Z) where
    lift : ∀ {r φ} → Tube (A z) r φ → Tube total r φ
    cap (box (lift b) w) = z , cap (box b w)
    wall (box (lift b) w) t p = z , wall (box b w) t p
    attach (box (lift b) w) p = cong (z ,_) (attach (box b w) p)
    agree (box (lift b) w) t p q = cong (z ,_) (agree (box b w) t p q)
    base-res (lift b) f = cong (z ,_) (base-res b f)
    wall-res (lift b) f e p q = cong (z ,_) (wall-res b f e p q)

  -- Reflection only needs discreteness at the chosen tag, and
  -- only compares a filler of a tagged boundary. There is no
  -- operation extracting an A z from an arbitrary element of total.
  module Reflect (z : Z) (small : SetAt z) where
    open Fixed z public using (lift)
    module Given {r φ} (b : Tube (A z) r φ) (d : Filler (lift b)) where
      private
        choose : ∀ w t (x : El total w t) → fst x ≡ z → Σ (El (A z) w t) λ y → x ≡ (z , y)
        choose w t (.z , x) refl = x , refl

        from-new : ∀ w t → fst (fill d (fresh w) (var (bound tt))) ≡ fst (fill d w t)
        from-new w t = cong fst (natural d (use t) {var (bound tt)} refl)

        select : ∀ w t → Σ (El (A z) w t) λ y → fill d w t ≡ (z , y)
        select w t = choose w t _ (trans (sym (from-new w t))
          (trans (from-new w (start r w)) (cong fst (same d w))))

      lower : Filler b
      fill lower w t = fst (select w t)
      same lower w = inject small (trans (sym (snd (select w _))) (same d w))
      on-wall lower w t p = inject small (trans (sym (snd (select w t))) (on-wall d w t p))
      natural lower {w} {v} f {t} {u} e = inject small
        (trans (sym (cong (res total f {t} e) (snd (select w t))))
          (trans (natural d f e) (snd (select v u))))

    reflect : Kan total → Kan (A z)
    reflect K b = Given.lower b (K (lift b))

-- Stable comparison of two independently filled boundaries.
-- The common parameters may themselves be mapped.
module Compare {X Y i j k l} {Z : Set i} {W : Set k} (A : Z → Line X j) (B : W → Line Y l)
               (d : Index X Y) (g : Z → W) (h : ∀ z → Change d (A z) (B (g z))) where
  module P = Sum A
  module Q = Sum B
  open P.Boundary using (tag; bottom; sides; parts)
  open Q.Boundary using () renaming (tag to tag′; bottom to bottom′; sides to sides′; parts to parts′)

  conversion : Change d P.total Q.total
  apply conversion w e (z , x) = g z , apply (h z) w e x

  module Check (K : ∀ z → Kan (A z)) (L : ∀ z → Kan (B z))
               (uniform : ∀ z → Preserves (h z) (K z) (L (g z)))
               {r φ} {b : Tube P.total r φ} {c : Tube Q.total (coord d r) (extent d φ)} where
    private
      New : W → Set (lsuc l)
      New y = Tube (B y) (coord d r) (extent d φ)

    Fits : ∀ {z t} → g z ≡ t → Tube (A z) r φ → New t → Set (lsuc (j ⊔ l))
    Fits {z} refl p q = Matches (h z) p q

    record Related (p : P.Boundary.Common b) (q : Q.Boundary.Common c) : Set (lsuc (k ⊔ j ⊔ l)) where
      field
        path : g (tag p) ≡ tag′ q
        data-at : Fits path (parts p) (parts′ q)
    open Related public

    private
      compare : ∀ {z t} (e : g z ≡ t) (p : Tube (A z) r φ) (q : New t) → Fits e p q →
                ∀ w {a u} (m : link d w a u) →
                  apply conversion w m (z , fill (K z p) (back d w) a) ≡ (t , fill (L t q) w u)
      compare {z} refl p q f w e = cong (g z ,_) (uniform z f w e)

    preserves : ∀ p q → Related p q → ∀ w {a u} (e : link d w a u) →
      apply conversion w e (fill (P.Boundary.solve b K p) (back d w) a) ≡ fill (Q.Boundary.solve c L q) w u
    preserves p q f = compare (path f) (parts p) (parts′ q) (data-at f)

    module Auto (s : IsSet W) (m : Matches conversion b c) (p : P.Boundary.Common b)
                (q : Q.Boundary.Common c) where
      private
        a = tag p
        u = parts p
        bot : ∀ w → apply conversion w (source d r w) (a , cap (box u (back d w))) ≡ cap (box c w)
        bot w = trans (cong (apply conversion w (source d r w)) (bottom p (back d w))) (caps m w)

        fits : ∀ {t} → (e : g a ≡ t) → (v : New t) →
               (∀ w → (t , cap (box v w)) ≡ cap (box c w)) →
               (∀ w y n → (t , wall (box v w) y n) ≡ wall (box c w) y n) → Fits e u v
        caps (fits refl v low side) w = inject s (trans (bot w) (sym (low w)))
        walls (fits refl v low side) w {x} {y} e l n = inject s
          (trans (cong (apply conversion w e) (sides p (back d w) x l))
            (trans (walls m w e l n) (sym (side w y n))))

      related : Related p q
      path related = cong fst (trans (bot generic) (sym (bottom′ q generic)))
      data-at related = fits (path related) (parts′ q) (bottom′ q) (sides′ q)

  whole : (s : IsSet Z) (t : IsSet W) (K : ∀ z → Kan (A z)) (L : ∀ y → Kan (B y)) →
          (∀ z → Preserves (h z) (K z) (L (g z))) →
          Preserves conversion (P.whole s K) (Q.whole t L)
  whole s t K L u {b = b} {c} m = Check.preserves K L u p q (Check.Auto.related K L u t m p q)
    where
      p = P.Boundary.Auto.recover b s
      q = Q.Boundary.Auto.recover c t
