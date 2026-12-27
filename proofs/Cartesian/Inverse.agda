{-# OPTIONS --safe --without-K #-}

-- A sequential limit of Cartesian lines. No component is required
-- to be a set. The comparison paths between levels are part of the
-- object. Do not infer equality by throwing those paths away.
module Cartesian.Inverse where

open import Foundation
import Cartesian.Higher as Higher
open import Cartesian.Faces using (Dim; act-dim)
open import Cartesian.Filling using (Box)
open import Cartesian.Uniform
open import Cartesian.Coherence using (Lifts; module Tower)
open import Cartesian.Container using (IsSet)
open import PathRules using (Rules)
open Box

-- One useful way to discharge the loop condition. Adding a layer
-- can depend on the old discrete shape, but not on a choice of
-- equality witness between old payloads. Even empty fibres work.
module Extension {i j k l} {P : Set i} {Q : Set j} (forget : P → Q)
                 {S : Set k} (discrete : IsSet S) (shape : Q → S)
                 (Extra : S → Set l)
                 (more : ∀ x → Extra (shape (forget x)))
                 (pack : (y : Q) → Extra (shape y) → P)
                 (projects : ∀ y e → forget (pack y e) ≡ y)
                 (round : ∀ x → pack (forget x) (more x) ≡ x) where
  private
    -- Normalise the section's computation at the chosen point,
    -- without assuming a judgmental beta or a triangle for pack.
    module PackAt (x : P) where
      D = λ y → shape y ≡ shape (forget x)
      put : ∀ y → D y → P
      put y p = pack y (subst Extra (sym p) (more x))
      fixes : ∀ y (e : D y) → forget (put y e) ≡ y
      fixes y p = projects y _

      lift-at : ∀ {y} (p : forget x ≡ y) (e : D y) →
                Σ (put (forget x) refl ≡ put y e) λ q →
                  trans (cong forget q) (fixes y e) ≡ trans (fixes (forget x) refl) p
      lift-at refl e with discrete e refl
      ... | refl = refl , sym (right (fixes (forget x) refl))
        where
          right : ∀ {a b : Q} (p : a ≡ b) → trans p refl ≡ p
          right refl = refl

  -- Transport the section to its actual basepoint, then cancel
  -- its possible residual loop by conjugation.
  private
    normalize : {x y : P} → y ≡ x → (e : forget y ≡ forget x) →
      ((p : forget x ≡ forget x) →
       Σ (y ≡ y) λ q → trans (cong forget q) e ≡ trans e p) →
      (p : forget x ≡ forget x) → Σ (x ≡ x) λ q → cong forget q ≡ p
    normalize {x} refl e solve p =
      fst ans , cancel e (snd ans)
      where
        ans = solve (trans (sym e) (trans p e))
        cancel : ∀ {u v : Q} {q r : v ≡ v} (d : v ≡ u) →
                 trans q d ≡ trans d (trans (sym d) (trans r d)) → q ≡ r
        cancel refl h = trans (sym (right _)) (trans h (right _))
          where
            right : ∀ {a b : Q} (s : a ≡ b) → trans s refl ≡ s
            right refl = refl

  lifts : Lifts forget
  lifts x = normalize (round x) (PackAt.fixes x _ refl) (λ p → PackAt.lift-at x p refl)

record System (X : Set) (i : Level) : Set (lsuc i) where
  field
    level : ℕ → Line X i
    down : ∀ n → Change fixed (level (suc n)) (level n)
    square : ∀ n → Square (down n)
    loops : ∀ n w t → Lifts (apply (down n) w {t} refl)
open System public

module Limit (R : Rules) {X i} (D : System X i) where
  open System D renaming (level to V; down to d; square to sq; loops to lift)

  record Cone (w : World X) (t : Coord w) : Set i where
    constructor cone
    field
      part : ∀ n → El (V n) w t
      edge : ∀ n → apply (d n) w refl (part (suc n)) ≡ part n
  open Cone public

  module Coherence (w : World X) (t : Coord w) where
    seq = Higher.seq (λ n → El (V n) w t) (λ n → apply (d n) w refl)
    rep : Higher.Iso (Cone w t) (Higher.Thread seq)
    rep = Higher.iso (λ a → Higher.thread (part a) (edge a))
                (λ z → cone (Higher.part z) (Higher.edge z)) (λ _ → refl) (λ _ → refl)
    open Higher.Cells R (Cone w t) seq rep public

    -- At order one the prescribed paths are exactly the projections
    -- of the assembled path. The same classification iterates above it.
    exact : ∀ {a b : Cone w t} (z : Higher.Thread (Higher.between (Higher.encode rep a) (Higher.encode rep b))) n →
      cong (λ u → part u n) (Higher.decode (classify 1 (origin , a , b)) z) ≡ Higher.part z n
    exact {a} {b} z n =
      trans (sym (at-part (Higher.decode code z))) (cong (λ k → Higher.part k n) (Higher.forth code z))
      where
        code = classify 1 (origin , a , b)
        at-part : ∀ {y} (p : a ≡ y) →
          Higher.part (Higher.encode (classify 1 (origin , a , y)) p) n ≡ cong (λ u → part u n) p
        at-part refl = refl

  object : Line X i
  El object = Cone
  part (res object f e a) n = res (V n) f e (part a n)
  edge (res object f e a) n =
    trans (sq n f e (part a (suc n))) (cong (res (V n) f e) (edge a n))

  module AlignAt {w t} where
    module E = Tower R (λ n → El (V n) w t) (λ n → apply (d n) w refl)
    close : {x y : Cone w t} (e : part x ≡ part y) →
            subst E.Edge e (edge x) ≡ edge y → x ≡ y
    close {cone a p} {cone .a .p} refl refl = refl

    ext : {x y : Cone w t} → (∀ n → part x n ≡ part y n) → x ≡ y
    ext {x} {y} h = close (fst P.chosen) P.coherent
      where module P = E.Align (edge x) (edge y) h (λ n → lift n w t)
  open AlignAt public using (ext)

  laws : (∀ n → Laws (V n)) → Laws object
  unit (laws l) w t a = ext λ n → unit (l n) w t (part a n)
  comp (laws l) f g e p a = ext λ n → comp (l n) f g e p (part a n)

  module BoxAt {r φ} (b : Tube object r φ) where
    project : ∀ n → Tube (V n) r φ
    cap (box (project n) w) = part (cap (box b w)) n
    wall (box (project n) w) t p = part (wall (box b w) t p) n
    attach (box (project n) w) p = cong (λ a → part a n) (attach (box b w) p)
    agree (box (project n) w) t p q = cong (λ a → part a n) (agree (box b w) t p q)
    base-res (project n) f = cong (λ a → part a n) (base-res b f)
    wall-res (project n) f e p q = cong (λ a → part a n) (wall-res b f e p q)

    compatible : ∀ n → Matches (d n) (project (suc n)) (project n)
    caps (compatible n) w = edge (cap (box b w)) n
    walls (compatible n) w {t} refl p q =
      trans (edge (wall (box b w) t p) n) (agree (box (project n) w) t p q)

  record Fillings : Set (lsuc i) where
    field
      K : ∀ n → Kan (V n)
      forget : ∀ n → Preserves (d n) (K (suc n)) (K n)

    kan : Kan object
    part (fill (kan b) w t) n = fill (K n (BoxAt.project b n)) w t
    edge (fill (kan b) w t) n = forget n (BoxAt.compatible b n) w {t} refl
    same (kan b) w = ext λ n → same (K n (BoxAt.project b n)) w
    on-wall (kan b) w t p = ext λ n → on-wall (K n (BoxAt.project b n)) w t p
    natural (kan b) f e = ext λ n → natural (K n (BoxAt.project b n)) f e
  open Fillings public

  -- Yoneda test in an arbitrary extra parameter type, which can itself
  -- carry paths of any order. No use of ext, or of proof uniqueness:
  -- the two maps below keep the specified comparisons definitionally.
  module Test {k} (Z : Set k) (w : World X) (t : Coord w) where
    record Family : Set (i ⊔ k) where
      field
        at-level : ∀ n → Z → El (V n) w t
        at-edge : ∀ n z → apply (d n) w refl (at-level (suc n) z) ≡ at-level n z
    open Family public

    assemble : Family → Z → Cone w t
    part (assemble a z) n = at-level a n z
    edge (assemble a z) n = at-edge a n z

    split : (Z → Cone w t) → Family
    at-level (split a) n z = part (a z) n
    at-edge (split a) n z = edge (a z) n

    beta : ∀ a → split (assemble a) ≡ a
    beta a = refl
    eta : ∀ a → assemble (split a) ≡ a
    eta a = refl

module Substitute (R : Rules) {X Y i j} (D : System X i) (D′ : System Y j) (δ : X → Dim Y)
                  (c : ∀ n → Change (sub δ) (level D n) (level D′ n))
                  (moves : ∀ n {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u)
                    (a : El (level D n) (pull δ w) t) →
                    res (level D′ n) f e (apply (c n) w refl a) ≡
                    apply (c n) v refl (res (level D n) (pull-map δ f) e a))
                  (commute : ∀ n w t (a : El (level D (suc n)) (pull δ w) t) →
                    apply (down D′ n) w refl (apply (c (suc n)) w refl a) ≡
                    apply (c n) w refl (apply (down D n) (pull δ w) refl a)) where
  module L = Limit R D
  module H = Limit R D′

  change : Change (sub δ) L.object H.object
  H.part (apply change w refl a) n = apply (c n) w refl (L.part a n)
  H.edge (apply change w {t} refl a) n =
    trans (commute n w t (L.part a (suc n))) (cong (apply (c n) w refl) (L.edge a n))

  natural-change : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u)
                   (a : L.Cone (pull δ w) t) →
                   res H.object f e (apply change w refl a) ≡
                   apply change v refl (res L.object (pull-map δ f) e a)
  natural-change f e a = H.ext λ n → moves n f e (L.part a n)
  module Refill = ChangeTube {P = L.object} {Q = H.object} δ change natural-change

  module Stable (K : L.Fillings) (N : H.Fillings)
                (stable : ∀ n → Preserves (c n) (L.K K n) (H.K N n)) where
    uniform : Preserves change (L.kan K) (H.kan N)
    uniform {r} {b = b} {a} m w {t} refl = H.ext λ n → stable n (match n) w {t} refl
      where
        match : ∀ n → Matches (c n) (L.BoxAt.project b n) (H.BoxAt.project a n)
        caps (match n) v = bottom (source (sub δ) r v) (cap (box b (pull δ v))) _ (caps m v)
          where
            bottom : ∀ {t u} (e : t ≡ u) (x : L.Cone (pull δ v) t) (y : H.Cone v u) →
                     apply change v e x ≡ y →
                     apply (c n) v e (L.part x n) ≡ H.part y n
            bottom refl x y p = cong (λ z → H.part z n) p
        walls (match n) v refl p q = cong (λ z → H.part z n) (walls m v refl p q)

    substitute = Refill.substitute {K = L.kan K} {L = H.kan N} uniform
    on-wall-after = Refill.on-restricted-wall {K = L.kan K} {L = H.kan N} uniform
