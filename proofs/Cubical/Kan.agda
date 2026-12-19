{-# OPTIONS --safe --cubical=no-glue #-}

module Cubical.Kan where

open import Cubical.Identity
open import Agda.Primitive.Cubical using (itIsOne)
open import Agda.Builtin.Cubical.Sub using (Sub; inS) renaming (primSubOut to out)

private
  variable
    i : Level
    A : Set i

-- The cap carries the side condition on the source face. Hence a
-- caller cannot construct a box whose specified walls disagree with it.
hcom : (φ : I) (wall : (r : I) → Partial φ A) → Sub A φ (wall i0) → A
hcom φ wall cap = primHComp wall (out cap)

on-wall : (wall : (r : I) → Partial i1 A) (cap : Sub A i1 (wall i0)) →
          Id (hcom i1 wall cap) (wall i1 itIsOne)
on-wall wall cap = refl

-- Fill the box at any intermediate coordinate. The two branches agree
-- on their intersection by the boundary of cap.
fill : (φ : I) (wall : (r : I) → Partial φ A) →
       Sub A φ (wall i0) → I → A
fill φ wall cap r = primHComp (λ s → λ where
    (φ = i1) → wall (r ∧ s) itIsOne
    (r = i0) → out cap) (out cap)

at-cap : (φ : I) (wall : (r : I) → Partial φ A) (cap : Sub A φ (wall i0)) →
         Id (fill φ wall cap i0) (out cap)
at-cap φ wall cap = refl

at-side : (wall : (r : I) → Partial i1 A) (cap : Sub A i1 (wall i0)) (r : I) →
          Id (fill i1 wall cap r) (wall r itIsOne)
at-side wall cap r = refl

-- The computation of Id.induction at refl and a Kan action on Id
-- coexist. Both endpoints, the carrier, and the proof may vary.
compose-id : (X : I → Set i) (a b : (r : I) → X r) (φ : I)
             (wall : (r : I) → Partial φ (Id (a r) (b r))) →
             Sub (Id (a i0) (b i0)) φ (wall i0) → Id (a i1) (b i1)
compose-id X a b φ wall cap =
  primComp (λ r → Id (a r) (b r)) wall (out cap)

id-on-wall : (X : I → Set i) (a b : (r : I) → X r)
             (wall : (r : I) → Partial i1 (Id (a r) (b r)))
             (cap : Sub (Id (a i0) (b i0)) i1 (wall i0)) →
             Id (compose-id X a b i1 wall cap) (wall i1 itIsOne)
id-on-wall X a b wall cap = refl

-- A homogeneous box in the universe has a type in the same universe as
-- its faces. No equivalence-to-path constructor is used.
fhcom : (φ : I) (wall : (r : I) → Partial φ (Set i)) →
        Sub (Set i) φ (wall i0) → Set i
fhcom = hcom

fhcom-on-wall : (wall : (r : I) → Partial i1 (Set i))
                (cap : Sub (Set i) i1 (wall i0)) →
                Id (fhcom i1 wall cap) (wall i1 itIsOne)
fhcom-on-wall = on-wall

-- Degeneration for a constant family on the full extent.
stationary : (x : A) → Id (primTransp (λ _ → A) i1 x) x
stationary x = refl
