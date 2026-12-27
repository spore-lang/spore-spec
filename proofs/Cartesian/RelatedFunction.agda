{-# OPTIONS --safe --without-K #-}

-- Extensionality acts on the comparison evidence, not just the
-- functions. Move the entire witness fibre over the two chosen
-- paths. In particular, no relation is assumed proof-irrelevant.
module Cartesian.RelatedFunction where

open import Foundation
open import Cartesian.Higher using (Iso; iso; encode; decode; back; forth; compose; rebase)
open import Cartesian.Coherence using (module Functions)
open import Cartesian.Relations using (Rel; Displayed; over; product)
open import PathRules using (Rules; module Derived)

private
  variable
    i j k h : Level
    X Y : Set i
    Z W : Set j

Total : ∀ {i j} {A : Set i} {B : Set j} → (A → B → Set k) → Set (i ⊔ j ⊔ k)
Total {A = A} {B} R = Σ (A × B) λ z → R (fst z) (snd z)

-- Rebase the two endpoints together. The inverse transports the
-- witness before inverting the fibre map. The fibre contraction
-- used by rebase supplies the triangle in the other direction.
lift : (R : X → Y → Set k) (S : Z → W → Set h) (e : Iso X Z) (d : Iso Y W) →
       (∀ x y → Iso (R x y) (S (encode e x) (encode d y))) → Iso (Total R) (Total S)
lift {X = X} {Y = Y} {Z = Z} {W = W} R S e d at = compose change (rebase both (λ z → S (fst z) (snd z)))
  where
    both : Iso (X × Y) (Z × W)
    encode both (x , y) = encode e x , encode d y
    decode both (z , w) = decode e z , decode d w
    back both (x , y) = cong₂ _,_ (back e x) (back d y)
    forth both (z , w) = cong₂ _,_ (forth e z) (forth d w)

    change : Iso (Total R) (Total (λ x y → S (encode e x) (encode d y)))
    encode change ((x , y) , p) = (x , y) , encode (at x y) p
    decode change ((x , y) , p) = (x , y) , decode (at x y) p
    back change ((x , y) , p) = cong ((x , y) ,_) (back (at x y) p)
    forth change ((x , y) , p) = cong ((x , y) ,_) (forth (at x y) p)

module For (M : Rules) where
  open Derived M using (funext)

  -- Compute with the actual projection at each argument. Its
  -- inverse must recover the prescribed paths pointwise.
  apply : ∀ {A : Set i} {B : A → Set j} (f g : ∀ a → B a) →
    Iso (f ≡ g) (∀ a → f a ≡ g a)
  apply f g = iso P.point (λ q → fst (P.realize q))
    (λ p → P.unique _ p (snd (P.realize (P.point p)))) (λ q → funext (snd (P.realize q)))
    where module P = Functions.Paths M f using (point; unique; realize)

  each : ∀ {A : Set i} {B : A → Set j} {C : A → Set k} →
    (∀ a → Iso (B a) (C a)) → Iso (∀ a → B a) (∀ a → C a)
  encode (each e) f x = encode (e x) (f x)
  decode (each e) g x = decode (e x) (g x)
  back (each e) f = funext λ x → back (e x) (f x)
  forth (each e) g = funext λ x → forth (e x) (g x)

  module AtInputs {i j} {X Y : Set i} (R : Rel X Y) {B : X → Set j} {C : Y → Set j}
    (S : Displayed R B C) (f : ∀ x → B x) (g : ∀ y → C y) (d : product R S f g) where
    -- At reflexivity the fibre map evaluates the comparison
    -- itself at all three arguments, including the witness r.
    steps : ∀ {f′ g′} (c : product R S f′ g′) (p : f ≡ f′) (q : g ≡ g′) →
      Iso (over (product R S) d c p q)
        (∀ x y r → over (S x y r) (d x y r) (c x y r)
          (encode (apply f f′) p x) (encode (apply g g′) q y))
    steps c refl refl = compose (apply d c) (each λ x →
      compose (apply (d x) (c x)) (each λ y → apply (d x y) (c x y)))
