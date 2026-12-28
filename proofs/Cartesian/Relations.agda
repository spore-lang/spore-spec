{-# OPTIONS --safe --without-K #-}

-- Binary logical relations on the shared part of the probe model.
-- The two runs can have different high types. A relation can have
-- arbitrary higher witnesses, including relations between relations.
module Cartesian.Relations where

open import Foundation
open import Cartesian.PointedEquiv using (Contr; Fib; IsEquiv; Equiv)

private
  variable
    i j k : Level
    X Y : Set i
    Z W : Set j

Rel : Set i → Set i → Set (lsuc i)
Rel {i} X Y = X → Y → Set i

-- A heterogeneous comparison between paths. Use this for both
-- Id and Path, which have different local evidence.
move : ∀ (R : Rel X Y) {x y x′ y′} → x ≡ x′ → y ≡ y′ → R x y → R x′ y′
move R refl refl a = a

over : ∀ (R : Rel X Y) {x y x′ y′} → R x y → R x′ y′ → Rel (x ≡ x′) (y ≡ y′)
over R a b p q = move R p q a ≡ b

Displayed : (R : Rel X Y) → (X → Set j) → (Y → Set j) → Set _
Displayed R B D = ∀ x y → R x y → Rel (B x) (D y)

product : (R : Rel X Y) {B : X → Set j} {D : Y → Set j} → Displayed R B D →
  Rel ((x : X) → B x) ((y : Y) → D y)
product R S f g = ∀ x y (r : R x y) → S x y r (f x) (g y)

sum : (R : Rel X Y) {B : X → Set j} {D : Y → Set j} → Displayed R B D →
  Rel (Σ X B) (Σ Y D)
sum R S (x , a) (y , b) = Σ (R x y) λ r → S x y r a b

maps : Rel X Y → Rel Z W → Rel (X → Z) (Y → W)
maps R S f g = ∀ x y → R x y → S (f x) (g y)

based : {x : X} (C : ∀ y → x ≡ y → Set j) → C x refl → ∀ y p → C y p
based C d _ refl = d

-- Simultaneous based induction, with an arbitrary dependent
-- motive for the relation itself. The third equality is data.
module Induction {i} {X Y : Set i} (R : Rel X Y) (x : X) (y : Y) (r : R x y) where
  module Motive {j} (B : ∀ x′ → x ≡ x′ → Set j) (D : ∀ y′ → y ≡ y′ → Set j)
      (S : ∀ x′ y′ (s : R x′ y′) p q → over R r s p q → Rel (B x′ p) (D y′ q))
      (a : B x refl) (b : D y refl) (c : S x y r refl refl refl a b) where
    first : ∀ x′ p → B x′ p
    first = based B a
    second : ∀ y′ q → D y′ q
    second = based D b
    related : ∀ x′ y′ s p q h → S x′ y′ s p q h (first x′ p) (second y′ q)
    related .x .y .r refl refl refl = c

-- Unfold the same three constructors as the internal predicate
-- (dependent product, dependent sum, Path). In particular the
-- contraction witnesses must themselves respect the relation.
contr : (R : Rel X Y) → Rel (Contr X) (Contr Y)
contr R (x , p) (y , q) = Σ (R x y) λ r → ∀ a b (s : R a b) → over R r s (p a) (q b)

module Pair {i j} {X Y : Set i} {Z W : Set j} (R : Rel X Y) (S : Rel Z W) where
  fibre : ∀ {f g} → maps R S f g → ∀ z w → S z w → Rel (Fib f z) (Fib g w)
  fibre h z w s (x , p) (y , q) = Σ (R x y) λ r → over S (h x y r) s p q

  test : ∀ {f g} → maps R S f g → Rel (IsEquiv f) (IsEquiv g)
  test h a b = ∀ z w (s : S z w) → contr (fibre h z w s) (a z) (b w)

  equivalences : Rel (Equiv X Z) (Equiv Y W)
  equivalences (f , a) (g , b) = Σ (maps R S f g) λ h → test h a b

  map-of : ∀ e d → equivalences e d → maps R S (fst e) (fst d)
  map-of e d = fst
