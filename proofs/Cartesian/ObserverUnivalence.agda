{-# OPTIONS --safe --without-K --two-level #-}

-- Interpret the equivalence predicate at an arbitrary open term,
-- retaining its proof fields. At a supplied environment these are
-- the very operations used in the closed univalence calculation.
module Cartesian.ObserverUnivalence where

open import Foundation
open import Cartesian.Paired
open import Cartesian.Higher using (decode)
open import Cartesian.ObserverSyntax using (line)
import Cartesian.Pointed as P
import Cartesian.ObserverEquality as Equality
import Cartesian.PointedEquiv as E
import Cartesian.Relations as Rel
import Cartesian.RelatedUnivalence as Related
import Cartesian.PairedUnivalence as Closed
open import Cartesian.PointedGlue using (Univalence)
open import PathRules using (Rules)

private
  variable
    J : Set
    h i j : Level

-- Arbitrary levels are allowed, since the path between two codes
-- lives one level higher than the type of equivalences.
module Predicate (V : Set) {J h i j} (Γ : Pair J h) (A : FamilyAt Γ i) (B : FamilyAt Γ j) where
  private
    row : ∀ {i} {Δ : P.Type J h} (C : P.Family Δ i) →
          ∀ α x → snd (P.forget Δ) α x → P.Type ⊤ i
    row C α x u = fst C x , λ _ → snd C α x u
    one : (Δ : P.Type J h) → P.Family Δ i → P.Family Δ j → P.Family Δ (i ⊔ j)
    one Δ F G = (λ x → E.Equiv (fst F x) (fst G x)) , λ α x u →
      snd (E.Internal.Pair.E V (row {Δ = Δ} F α x u) (row {Δ = Δ} G α x u)) tt

  equivalence : FamilyAt Γ (i ⊔ j)
  L equivalence = one (left Γ) (L A) (L B)
  R equivalence = one (right Γ) (R A) (R B)
  D equivalence x y p = Rel.Pair.equivalences (D A x y p) (D B x y p)

  specializes : ∀ γ → fibre Γ equivalence γ ≡ Closed.Pred.E V (fibre Γ A γ) (fibre Γ B γ)
  specializes γ = refl

module For (M : Rules) (V : Set) {J h i} (u : Univalence i)
    (Γ : Pair J h) (A B : FamilyAt Γ i) where
  open Predicate V Γ A B using (equivalence)
  code = decode (families Γ i)
  Pth = Equality.Model.Both.eq V Γ (constant Γ (universe J i)) (code A) line (code B)

  forward : Section Γ Pth → Section Γ equivalence
  l (forward p) = (λ x → E.path-to-equiv (fst (l p) x)) ,
    λ α x v → P.basepoint (snd (L equivalence) α x v (E.path-to-equiv (fst (l p) x)))
  r (forward p) = (λ y → E.path-to-equiv (fst (r p) y)) ,
    λ α y w → P.basepoint (snd (R equivalence) α y w (E.path-to-equiv (fst (r p) y)))
  preserves (forward p) x y a = Related.For.Change.forward M u (D A x y a) (D B x y a)
    _ _ (preserves p x y a)

  inverse : Section Γ equivalence → Section Γ Pth
  fst (l (inverse e)) x = fst (fst (u _ _ (fst (l e) x)))
  fst (r (inverse e)) y = fst (fst (u _ _ (fst (r e) y)))
  snd (l (inverse e)) α x v _ =
    subst (λ Z → Z → P.Pointed i) (sym (fst (l (inverse e)) x)) (snd (L B) α x v)
  snd (r (inverse e)) α y w _ =
    subst (λ Z → Z → P.Pointed i) (sym (fst (r (inverse e)) y)) (snd (R B) α y w)
  preserves (inverse e) x y a = Related.For.Change.inverse M u (D A x y a) (D B x y a)
    _ _ (preserves e x y a)

  module AtEnv (γ : Value Γ) where
    module C = Closed.Types M V u (fibre Γ A γ) (fibre Γ B γ) using (ua; forward)
    on-path : ∀ p → at Γ equivalence (forward p) γ ≡ C.forward (at Γ Pth p γ)
    on-path p = refl
    on-equivalence : ∀ e → at Γ Pth (inverse e) γ ≡ C.ua (at Γ equivalence e γ)
    on-equivalence e = refl
