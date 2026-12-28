{-# OPTIONS --safe --without-K #-}

-- Univalence is itself related. The proof includes the full
-- isEquiv evidence for path-to-equiv, not just compatibility
-- of the two forward functions.
module Cartesian.RelatedUnivalence where

open import Foundation
open import Cartesian.PointedEquiv using (Equiv; identity; IsEquiv; equiv; path-to-equiv)
open import Cartesian.PointedGlue using (Univalence)
open import Cartesian.RelatedEquiv using (module Law)
open import Cartesian.Relations
open import Cartesian.Higher using (Iso; encode; decode; module Identity)
open import PathRules using (Rules; module Derived)

module For (M : Rules) {i} (u : Univalence i) where
  open Derived M using (funext)
  open Law M using (module Maps)

  private
    -- A relation can vary pointwise over the entire universe.
    Space : Set i → Set (lsuc i)
    Space X = Σ (Set i) (Equiv X)
    origin : ∀ X → Space X
    origin X = X , identity X
    single : ∀ X d → origin X ≡ d
    single X (Y , e) = step (fst (fst (u X Y e))) e (snd (fst (u X Y e)))
      where
        step : ∀ {Y} (p : X ≡ Y) e → path-to-equiv p ≡ e → origin X ≡ (Y , e)
        step refl ._ refl = refl

  module Same {X Y : Set i} (R : Rel X Y) where
    -- At shared identities, the remaining classification is
    -- univalence on an entire family of spaces of comparisons.
    module AtRel S = Maps R S (snd (identity X)) (snd (identity Y)) using (module Given)
    E : Rel X Y → Set i
    E S = Pair.equivalences R S (identity X) (identity Y)

    private
      Total = Σ (Rel X Y) E
      Families = ∀ x y → Space (R x y)
      out : Total → Families
      out (S , h , t) x y = S x y , h x y , AtRel.Given.observe S h t x y
      into : Families → Total
      into F = S , h , AtRel.Given.build S h (λ x y → snd (snd (F x y)))
        where
          S = λ x y → fst (F x y)
          h = λ x y → fst (snd (F x y))

      cancel : ∀ a → into (out a) ≡ a
      cancel (S , h , t) = cong (λ v → S , h , v) (AtRel.Given.unique S h _ t)
      start : Families
      start x y = origin (R x y)
      initial : E R
      initial = snd (into start)
      all : ∀ a → _≡_ {A = Total} (R , initial) a
      all a = trans (cong into (funext λ x → funext λ y → single (R x y) (out a x y))) (cancel a)

    classify : ∀ S → Iso (R ≡ S) (E S)
    classify = Identity.code R E initial all

  module Change {X Y Z W : Set i} (R : Rel X Y) (S : Rel Z W) where
    Paths = over Rel R S
    Equivs = Pair.equivalences R S
    classify : ∀ p q → Iso (Paths p q) (Equivs (path-to-equiv p) (path-to-equiv q))
    classify p q = code R S p q
      where
        code : ∀ {X Y Z W : Set i} (A : Rel X Y) (B : Rel Z W) (p : X ≡ Z) (q : Y ≡ W) →
          Iso (over Rel A B p q) (Pair.equivalences A B (path-to-equiv p) (path-to-equiv q))
        code A B refl refl = Same.classify A B

    forward : maps Paths Equivs path-to-equiv path-to-equiv
    forward p q = encode (classify p q)
    -- This is precisely the translation of the standard term
    -- isEquiv (Path.to_equiv). The levels of paths and equivalences
    -- may differ, so the cross-level criterion is essential here.
    univalent : Pair.test Paths Equivs forward (u X Z) (u Y W)
    univalent = Maps.Given.build Paths Equivs (u X Z) (u Y W) forward
      (λ p q → snd (equiv (classify p q)))

    ua : ∀ {A B : Set i} → Equiv A B → A ≡ B
    ua {A} {B} e = fst (fst (u A B e))
    module Round = Maps.Given.Inverse Paths Equivs (u X Z) (u Y W) forward univalent
    inverse : maps Equivs Paths ua ua
    inverse = Round.inv
    open Round public using () renaming (source to round-path; target to round-equiv)

    -- Transport along any related pair of type paths preserves
    -- the witness, including when the paths came from Glue.
    transport : ∀ p q → Paths p q →
      maps R S (fst (path-to-equiv p)) (fst (path-to-equiv q))
    transport p q h = fst (forward p q h)
