{-# OPTIONS --safe --without-K #-}

-- Relational interpretation of isEquiv. A related pair of maps
-- with contractible fibres is a related equivalence exactly when
-- the map on EACH space of witnesses is itself an equivalence.
module Cartesian.RelatedEquiv where

open import Foundation
open import Cartesian.PointedEquiv using (Contr; IsEquiv; module Props)
open import Cartesian.Relations
open import Cartesian.Higher using (Iso; iso)
open import PathRules using (Rules; module Derived)

module Law (M : Rules) where
  open Derived M using (funext)
  open Props M using (sides; proof)

  module Centre {i} {X Y : Set i} (R : Rel X Y) (a : Contr X) (b : Contr Y) where
    private
      x = fst a
      y = fst b

      fixed : ∀ c → move R (snd a x) (snd b y) c ≡ c
      fixed c = cong₂ (λ p q → move R p q c)
        (sides a x x (snd a x) refl) (sides b y y (snd b y) refl)

      middle : contr R a b → Contr (R x y)
      middle (c , f) = c , λ v → trans (sym (fixed c)) (f x y v)

    whole : contr R a b → ∀ u v → Contr (R u v)
    whole h u v = subst (λ w → Contr (R u w)) (snd b v)
      (subst (λ w → Contr (R w y)) (snd a u) (middle h))

    assemble : (∀ u v → Contr (R u v)) → contr R a b
    assemble h = fst (h x y) , λ u v s →
      trans (sym (snd (h u v) _)) (snd (h u v) s)

    unique : ∀ h k → _≡_ {A = contr R a b} h k
    unique h k = align k (snd (middle h) (fst k))
      where
        align : ∀ d → fst h ≡ fst d → h ≡ d
        align (._ , g) refl = cong (fst h ,_) (funext λ u → funext λ v → funext λ s →
          sides (whole h u v) _ _ (snd h u v s) (g u v s))

  module Maps {i j} {X Y : Set i} {Z W : Set j} (R : Rel X Y) (S : Rel Z W)
      {f : X → Z} {g : Y → W} (a : IsEquiv f) (b : IsEquiv g) where
    open Pair R S

    module Given (h : maps R S f g) where
      module AtTarget z w s = Centre (fibre h z w s) (a z) (b w)
      All = ∀ x y → IsEquiv (h x y)

      -- Evaluate the two fibres at their actual source arguments.
      observe : test h a b → All
      observe t x y s = AtTarget.whole (f x) (g y) s (t (f x) (g y) s) (x , refl) (y , refl)

      build : All → test h a b
      build t z w s = AtTarget.assemble z w s (each z w s)
        where
          each : ∀ z w s p q → Contr (fibre h z w s p q)
          each ._ ._ s (x , refl) (y , refl) = t x y s

      unique : ∀ u v → _≡_ {A = test h a b} u v
      unique u v = funext λ z → funext λ w → funext λ s → AtTarget.unique z w s (u z w s) (v z w s)

      exact : Iso (test h a b) All
      exact = iso observe build (λ _ → unique _ _)
        (λ t → funext λ x → funext λ y → proof (h x y) (observe (build t) x y) (t x y))

      -- Read an inverse from the related centres themselves. This
      -- keeps the two round trips synchronized with the given ones.
      module Inverse (t : test h a b) where
        inv : maps S R (λ z → fst (fst (a z))) (λ w → fst (fst (b w)))
        inv z w s = fst (fst (t z w s))
        target : ∀ z w s → over S (h _ _ (inv z w s)) s
          (snd (fst (a z))) (snd (fst (b w)))
        target z w s = snd (fst (t z w s))

        private
          project : ∀ z w s {m n v w′} (p : m ≡ v) (q : n ≡ w′) (c : fibre h z w s m n) →
            move R (cong fst p) (cong fst q) (fst c) ≡ fst (move (fibre h z w s) p q c)
          project z w s refl refl c = refl

        source : ∀ x y r → over R (inv _ _ (h x y r)) r
          (cong fst (snd (a (f x)) (x , refl))) (cong fst (snd (b (g y)) (y , refl)))
        source x y r = trans
          (project _ _ (h x y r) (snd (a (f x)) (x , refl)) (snd (b (g y)) (y , refl)) (fst witness))
          (cong fst (snd witness (x , refl) (y , refl) (r , refl)))
          where witness = t _ _ (h x y r)
