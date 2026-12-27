{-# OPTIONS --safe --without-K #-}

-- Stability of normalized boundaries when the shared parameter
-- itself has higher paths. The new generic world usually differs
-- from the old one, so their chosen parameters need not coincide.
module Cartesian.ReindexBundle where

open import Foundation
open import Cartesian.Faces using (Dim; var; end; act-dim; restrict)
open import Cartesian.Uniform
open import Cartesian.Filling using (Box)
open import Cartesian.Kripke using (AtDim; at-dim; one; arrow; hit; _∙_; module Category)
open import Cartesian.Bundle using (module Sum; module Compare)
open import Cartesian.Cocycle using (module Boundary)
open import PathRules using (Rules)
open Box

private
  variable
    i j k : Level

  -- The correction in the fibre contributes a reflexive path
  -- after projection, including when the rest is a nontrivial loop.
  project : ∀ {Z : Set i} {P : Z → Set j} {Q : Z → Set k}
    (F : ∀ z → P z → Q z) {z} {x : P z} {y : Σ Z P} {u : Q z}
    (e : u ≡ F z x) (p : (z , x) ≡ y) →
    cong fst (trans (cong (z ,_) e) (cong (λ a → fst a , F (fst a) (snd a)) p)) ≡ cong fst p
  project F refl refl = refl

  simple : ∀ {Z : Set i} {P : Z → Set j} {Q : Z → Set k} (F : ∀ z → P z → Q z)
    {x y : Σ Z P} (p : x ≡ y) →
    cong fst (cong (λ a → fst a , F (fst a) (snd a)) p) ≡ cong fst p
  simple F refl = refl

  append : ∀ {Z : Set i} {a b c d : Z} (p : a ≡ b) (x : b ≡ c) (y : a ≡ c)
    (u v : c ≡ d) (z : a ≡ d) → trans p x ≡ y → u ≡ v → trans y v ≡ z → trans p (trans x u) ≡ z
  append refl _ _ _ _ _ refl refl refl = refl

  retreat : ∀ {Z : Set i} {a b c d : Z} (p : a ≡ b) (x : b ≡ c) (y : a ≡ c)
    (u v : d ≡ c) (z : a ≡ d) → trans p x ≡ y → u ≡ v → trans z v ≡ y → trans p (trans x (sym u)) ≡ z
  retreat refl _ _ refl _ refl refl refl refl = refl

  match-at : ∀ {Z : Set i} (P : Z → Set k) {a b} (s : a ≡ b) {x : P a} {y : P b} {u : Σ Z P}
    (p : (a , x) ≡ u) (q : (b , y) ≡ u) → trans s (cong fst q) ≡ cong fst p → subst P s x ≡ y
  match-at P s p q e = cancel s (cong fst q) (cong fst p) e (over p) (over q)
    where
      over : ∀ {x y} (u : x ≡ y) → subst P (cong fst u) (snd x) ≡ snd y
      over refl = refl
      cancel : ∀ {a b c} (s : a ≡ b) (t : b ≡ c) (v : a ≡ c) → trans s t ≡ v →
        ∀ {x y z} → subst P v x ≡ z → subst P t y ≡ z → subst P s x ≡ y
      cancel refl refl _ refl p q = trans p (sym q)

module ChangeBase (R : Rules) {X Y i j k} {Z : Set i} (δ : X → Dim Y)
  (A : Z → Line X j) (B : Z → Line Y k) (h : ∀ z → Change (sub δ) (A z) (B z))
  (commute : ∀ z {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u) x →
    res (B z) f {t} e (apply (h z) w {t} refl x) ≡ apply (h z) v {u} refl (res (A z) (pull-map δ f) {t} e x))
  where
  module P = Sum A
  module Q = Sum B
  module C = Compare A B (sub δ) id h
  open C public using (conversion)
  module D = Category.Reindex R δ

  square : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u) g →
    res Q.total f {t} e (apply conversion w {t} refl g) ≡
    apply conversion v {u} refl (res P.total (pull-map δ f) {t} e g)
  square f {t} e (z , x) = cong (z ,_) (commute z f {t} e x)
  module Tubes = ChangeTube δ conversion square

  private
    old = Pull.original {A = P.total} δ
    send : ∀ w t z → El (A z) (pull δ w) t → El (B z) w t
    send w t z = apply (h z) w {t} refl

    cap-path : ∀ {r φ} (b : Tube P.total r φ) → ∀ {w v} (f : w ⇒ v) →
      cong fst (base-res (Tubes.tube r b) f) ≡ cong fst (base-res b (pull-map δ f))
    cap-path {end a} b {w} {v} f = project (send v (end a))
      (commute _ f {end a} refl (snd (cap (box b (pull δ w))))) (base-res b (pull-map δ f))
    cap-path {var x} b {w} {v} f = project (send v (start (δ x) v))
      (commute _ f {start (δ x) w} (at-source f (δ x)) (snd (cap (box b (pull δ w)))))
      (base-res b (pull-map δ f))

    -- Specializing the coordinate of a wall first and reindexing
    -- the source first describe the same attachment. Splitting the
    -- source makes its two actual coordinates judgmentally equal.
    original-edge : ∀ {r φ} (b : Tube P.total r φ) w p →
      fst (wall (box b (pull δ w)) (start (act-dim δ r) w) (old φ w p)) ≡ fst (cap (box b (pull δ w)))
    original-edge {r} {φ} b w p = trans
      (cong (λ t → fst (wall (box b (pull δ w)) t (old φ w p))) (sym (source (sub δ) r w)))
      (cong fst (attach (box b (pull δ w)) (old φ w p)))

    edge-path : ∀ {r φ} (b : Tube P.total r φ) → ∀ w p →
      cong fst (attach (box (Tubes.tube r b) w) p) ≡ original-edge b w p
    edge-path {end a} {φ} b w p = simple (send w (end a)) (attach (box b (pull δ w)) (old φ w p))
    edge-path {var x} {φ} b w p = simple (send w (start (δ x) w)) (attach (box b (pull δ w)) (old φ w p))

    original-at-source : ∀ {r φ} (b : Tube P.total r φ) (d : P.Boundary.Compatible b) w p →
      trans (P.Boundary.wall-tag b (pull δ w) (start (act-dim δ r) w) (old φ w p)) (original-edge b w p)
      ≡ P.Boundary.cap-tag b (pull δ w)
    original-at-source {end _} {φ} b d w p = P.Boundary.corner d (pull δ w) (old φ w p)
    original-at-source {var _} {φ} b d w p = P.Boundary.corner d (pull δ w) (old φ w p)

    original-corner : ∀ {r φ} (b : Tube P.total r φ) (d : Boundary.Coherent R A b)
      {w v} (f : w ⇒ v) p q →
      trans (Boundary.face R A b (at-dim {t = start (act-dim δ r) w} (pull-map δ f) (at-source f (act-dim δ r)))
              (old φ w p) (old φ v q)) (original-edge b v q) ≡
      trans (original-edge b w p) (Boundary.base-path R A b (pull-map δ f))
    original-corner {end a} {φ} b d {w} {v} f p q =
      Boundary.attaches d (pull-map δ f) (old φ w p) (old φ v q)
    original-corner {var x} {φ} b d {w} {v} f p q =
      Boundary.attaches d (pull-map δ f) (old φ w p) (old φ v q)

  module Pulling {r φ} (b : Tube P.total r φ) where
    c = Tubes.tube r b
    module Old = Boundary R A b
    module New = Boundary R B c
    a = old φ
    private
      variable
        w v u : World Y

    face-path : ∀ {s t} (f : AtDim {w = w} {v} s t) p q →
      New.face f p q ≡ Old.face (D.pull-dim f) (a w p) (a v q)
    face-path {w} {v} {s} {t} f p q = project (send v t)
      (commute _ (arrow f) {s} (hit f) (snd (wall (box b (pull δ w)) s (a w p))))
      (wall-res b (pull-map δ (arrow f)) {s} (hit f) (a w p) (a v q))

    -- These comparisons are inherited from the original Tube.
    -- No laws about the fibres of A and B enter the projection.
    coherent : Old.Coherent → New.Coherent
    New.caps-compose (coherent d) f g =
      trans (cong₂ trans (cap-path b f) (cap-path b g))
        (trans (Old.caps-compose d (pull-map δ f) (pull-map δ g))
          (trans (cong Old.base-path (D.chains f g)) (sym (cap-path b (chain f g)))))
    New.faces-compose (coherent d) {w} {v} {u} f g p q l =
      trans (cong₂ trans (face-path f p q) (face-path g q l))
        (trans (Old.faces-compose d (D.pull-dim f) (D.pull-dim g) (a w p) (a v q) (a u l))
          (trans (cong (λ x → Old.face x (a w p) (a u l)) (D.compose f g)) (sym (face-path (f ∙ g) p l))))
    New.attaches (coherent d) {w} {v} f p q =
      trans (cong₂ trans (face-path (at-dim {t = start (act-dim δ r) w} f (at-source f (act-dim δ r))) p q)
                           (edge-path b v q))
        (trans (original-corner b d f p q) (sym (cong₂ trans (edge-path b w p) (cap-path b f))))
    New.agrees (coherent d) w t p q =
      trans (simple (send w t) (agree (box b (pull δ w)) t (a w p) (a w q)))
        (trans (Old.agrees d (pull δ w) t (a w p) (a w q))
          (sym (trans (face-path (one {w = w} t) p q)
                      (cong (λ x → Old.face x (a w p) (a w q)) (D.identity w t)))))

    module O = P.Boundary b
    module N = Q.Boundary c

    shift : O.start-tag ≡ N.start-tag
    shift = O.cap-tag (pull δ generic)

    -- Every route through the newly chosen generic world has
    -- the same projection as the old route to the same boundary.
    module Routes (d : O.Compatible) where
      lower : ∀ w → trans shift (N.cap-tag w) ≡ O.cap-tag (pull δ w)
      lower w = trans (cong (trans shift) (cap-path b (to w))) (O.lower d (pull-map δ (to w)))

      private
        source-at = start (act-dim δ r)
        path : ∀ w t p → O.start-tag ≡ fst (wall (box c w) t p)
        path w t p = O.wall-tag (pull δ w) t (a w p)

        corner : ∀ w p → trans shift (N.side-tag w p) ≡ path w (source-at w) p
        corner w p = retreat shift (N.cap-tag w) (O.cap-tag (pull δ w))
          (New.edge w p) (original-edge b w p) (path w (source-at w) p)
          (lower w) (edge-path b w p) (original-at-source b d w p)

        use-new : ∀ w t → AtDim {w = fresh w} {w} (N.axis w) t
        use-new w t = at-dim (use t) refl
        up : ∀ w → Side (restrict δ φ) w → Side (restrict δ φ) (fresh w)
        up = extend (restrict δ φ)

        high : ∀ w p → trans shift (N.top-tag w p) ≡ path (fresh w) (N.axis w) (up w p)
        high w p = retreat shift (N.side-tag w p) (path w (source-at w) p)
          (N.from-new w p (source-at w))
          (Old.face (D.pull-dim (use-new w (source-at w))) (a (fresh w) (up w p)) (a w p))
          (path (fresh w) (N.axis w) (up w p)) (corner w p) (face-path (use-new w (source-at w)) (up w p) p)
          (O.lateral d (pull-map δ (use {w = w} (source-at w))) {N.axis w} refl (a (fresh w) (up w p)) (a w p))

      lateral : ∀ w t p → trans shift (N.wall-tag w t p) ≡ O.wall-tag (pull δ w) t (a w p)
      lateral w t p = append shift (N.top-tag w p) (path (fresh w) (N.axis w) (up w p))
        (N.from-new w p t) (Old.face (D.pull-dim (use-new w t)) (a (fresh w) (up w p)) (a w p))
        (path w t p) (high w p) (face-path (use-new w t) (up w p) p)
        (O.lateral d (pull-map δ (use {w = w} t)) {N.axis w} refl (a (fresh w) (up w p)) (a w p))

    module Stable (K : ∀ z → Kan (A z)) (L : ∀ z → Kan (B z))
                  (uniform : ∀ z → Preserves (h z) (K z) (L z)) where
      module Check = C.Check K L uniform {b = b} {c}

      -- Compare in the correct fibre before discarding the paths.
      private
        row : ∀ w → Coord w → Z → Set k
        row w t z = El (B z) w t

        fits : ∀ {z t} (s : z ≡ t) (u : Tube (A z) r φ)
          (v : Tube (B t) (act-dim δ r) (restrict δ φ)) →
          (∀ w → subst (row w (start (act-dim δ r) w)) s
            (apply (h z) w (source (sub δ) r w) (cap (box u (pull δ w)))) ≡ cap (box v w)) →
          (∀ w l p → subst (row w l) s
            (send w l z (wall (box u (pull δ w)) l (a w p))) ≡ wall (box v w) l p) →
          Check.Fits s u v
        caps (fits refl u v low side) = low
        walls (fits {z} refl u v low side) w {l} refl p q =
          trans (cong (send w l z) (agree (box u (pull δ w)) l p (a w q))) (side w l q)

      module Run (d : O.Compatible) (d′ : N.Compatible) where
        p = O.straighten d
        q = N.straighten d′

        related : Check.Related p q
        Check.path related = shift
        Check.data-at related = fits shift (O.parts p) (N.parts q)
          (λ w → match-at (row w (start (act-dim δ r) w)) shift
            (cong (apply conversion w (source (sub δ) r w)) (O.bottom p (pull δ w))) (N.bottom q w)
            (trans (cong (trans shift) (N.projects-cap d′ w))
              (trans (Routes.lower d w)
                (sym (trans (simple (λ z → apply (h z) w (source (sub δ) r w)) (O.bottom p (pull δ w)))
                            (O.projects-cap d (pull δ w)))))))
          (λ w t l → match-at (row w t) shift
            (cong (apply conversion w {t} refl) (O.sides p (pull δ w) t (a w l))) (N.sides q w t l)
            (trans (cong (trans shift) (N.projects-wall d′ w t l))
              (trans (Routes.lateral d w t l)
                (sym (trans (simple (send w t) (O.sides p (pull δ w) t (a w l)))
                            (O.projects-wall d (pull δ w) t (a w l)))))))

        substitute : ∀ w t → apply conversion w {t} refl (fill (O.solve K p) (pull δ w) t) ≡
                              fill (N.solve L q) w t
        substitute w t = Check.preserves p q related w {t} refl

        new-wall : ∀ w t l → apply conversion w {t} refl (fill (O.solve K p) (pull δ w) t)
                         ≡ wall (box c w) t l
        new-wall w t l = trans (substitute w t) (on-wall (N.solve L q) w t l)

      module Recompute (d : Old.Coherent) = Run (Old.Along.compatible d) (New.Along.compatible (coherent d))
