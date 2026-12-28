{-# OPTIONS --safe --cubical #-}

-- For equality of these *structured* codes, equivalences of the
-- local data carry the points, the homogeneous action and its
-- specified computation on those points.
module Cubical.PointedUniverse where

open import Foundation
open import Cartesian.Pointed
open import Cartesian.PointedKan using (module Cubes)
open import Cartesian.Decision using (Decide)
open import Cartesian.Uniform using (World; Names; Coord)
open import Cartesian.Faces using (Dim)
open import Cartesian.Higher using (Iso; encode; decode; forth)
open import Cartesian.Singular using (module Orders)
open import Cubical.Glue using (identity; single; Target)
open import Cubical.Kernel using (model)
open import Cubical.MatchingUniverse using (System; plain; module Layer)
open import Agda.Builtin.Cubical.Glue using (_≃_)
open System

private
  variable
    i : Level

private
  move : {X Y : Set i} → X ≃ Y → Structure X → Structure Y
  move {i} {X} {Y} e = subst Structure (decode (paths-of (plain i) X Y) e)

  stays : {X : Set i} (s : Structure X) → move (identity X) s ≡ s
  stays {i} {X} s = cong (λ p → subst Structure p s)
    (Cartesian.Higher.back (paths-of (plain i) X X) refl)

Preserving : Pointed i → Pointed i → Set i
Preserving (X , s) (Y , t) = Σ (X ≃ Y) λ e → move e s ≡ t

private
  shrink : (A : Pointed i) (B : Σ (Pointed i) (Preserving A)) →
    (A , identity (fst A) , stays (snd A)) ≡ B
  shrink (X , s) ((Y , t) , e , q) = follow (Y , e) (single X (Y , e)) t q
    where
      attach : (b : Target X) (t : Structure (fst b)) → move (snd b) s ≡ t →
        Σ _ (Preserving (X , s))
      attach (Y , e) t p = (Y , t) , e , p

      origin = X , identity X
      base : ∀ t p → attach origin (move (identity X) s) refl ≡ attach origin t p
      base ._ refl = refl
      follow : ∀ b → origin ≡ b → ∀ t p →
        attach origin s (stays s) ≡ attach b t p
      follow ._ refl t p = trans (sym (base s (stays s))) (base t p)

pointed : ∀ i → System (Pointed i) fst
Equiv (pointed i) = Preserving
run (pointed i) e = fst (fst e)
unit (pointed i) A = identity (fst A) , stays (snd A)
trivial (pointed i) A x = refl
unique (pointed i) = shrink

module Local (J : Set) (i : Level) where
  system : System (Type J i) El
  system = Layer.step (plain i) J (pointed i)

  E : Type J i → Type J i → Set i
  E (X , H) (Y , K) = Σ (X ≃ Y) λ e → ∀ α x → Preserving (H α x) (K α (fst e x))

  univalent : ∀ A B → Iso (A ≡ B) (E A B)
  univalent = paths-of system
  module Higher A B = Orders (univalent A B)

  action : ∀ A B → E A B → El A → El B
  action A B (e , k) (x , h) = fst e x , λ α → fst (fst (k α x)) (h α)
  compute : ∀ A B e x → subst El (decode (univalent A B) e) x ≡ action A B e x
  compute A B e x = trans (transport system (decode (univalent A B) e) x)
    (cong (λ d → action A B d x) (forth (univalent A B) e))

-- The very cells of the classifier with coherent filling.
module Classifier {V} (eq : Decide V) {X} (i : Level) where
  open Cubes.Universe model eq {X} i public using (classify; moves; stable; computes; coe; module Fill; module Again)
  module Here (w : World X) = Local (Names w → Dim V) i
