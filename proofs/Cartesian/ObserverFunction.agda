{-# OPTIONS --safe --without-K --two-level #-}

-- Pointwise equality and extensionality at a pure function
-- type. Its argument and its result may be runtime arrows.
module Cartesian.ObserverFunction where

open import Foundation
open import Cartesian.ObserverEquality using (module Model)
open import Cartesian.ObserverSyntax using (line; strict)
open import Cartesian.Paired
open import Cartesian.Higher using (Iso; iso; encode; decode; back; forth; compose)
open import Cartesian.PointedEquality using (Mark; keep; other)
open import Cartesian.Coherence using (module Functions)
import Cartesian.RelatedFunction as RF
import Cartesian.Relations as Rel
import Cartesian.Pointed as T
open import Cartesian.OpenProducts using (Term; module Scope)
open import PathRules using (Rules; module Derived)

-- Map a strict witness along evaluation. Passing through
-- Path and back here would send even 'keep' to 'other'.
private
  map-id : ∀ {i j} {X : Set i} {Y : Set j} (H : X → Set i) (K : Y → Set j)
    (f : X → Y) (k : ∀ x → H x → K (f x)) {x y a b p} →
    Mark H x a y b p → Mark K (f x) (k x a) (f y) (k y b) (cong f p)
  map-id H K f k keep = keep
  map-id H K f k other = other

module Single (M : Rules) (V : Set) {J h i j} (Γ : T.Type J h) (A : T.Family Γ i)
    (B : T.Family (T.sum Γ A) j)
    (f g : Term Γ (Scope.Over.Π Γ A B)) where
  open Scope.Over Γ A B using (abstract-pure) renaming (Π to F)
  open Model V using (module One)
  open Derived M using (funext)
  module Path x = Functions.Paths M (fst f x) using (realize; unique; point)
  Outer = One.eq Γ F f line g
  Inner = One.eq (T.sum Γ A) B (decode abstract-pure f) line (decode abstract-pure g)

  -- The two local maps just transpose arguments. At the shared
  -- type, recover the specified component paths, not just endpoints.
  step : Iso (Term Γ Outer) (Term (T.sum Γ A) Inner)
  fst (encode step p) (x , a) = Path.point x (fst p x) a
  snd (encode step p) α (x , a) (u , v) t = snd p α x u t a v
  fst (decode step p) x = fst (Path.realize x (λ a → fst p (x , a)))
  snd (decode step p) α x u t a v = snd p α (x , a) (u , v) t
  back step (p , h) = cong (_, h) (funext λ x → Path.unique x _ (p x)
    (snd (Path.realize x (Path.point x (p x)))))
  forth step (p , h) = cong (_, h) (funext λ { (x , a) →
    snd (Path.realize x (λ z → p (x , z))) a })

private
  Witness : ∀ {J h i} (Γ : Pair J h) (A : FamilyAt Γ i) →
    Term (left Γ) (L A) → Term (right Γ) (R A) → Set (h ⊔ i)
  Witness Γ A u v = Rel.product (relates Γ) (D A) (fst u) (fst v)
  split : ∀ {J h i} (Γ : Pair J h) (A : FamilyAt Γ i) →
    Iso (Section Γ A) (RF.Total (Witness Γ A))
  encode (split Γ A) p = (l p , r p) , preserves p
  decode (split Γ A) ((x , y) , h) = section x y h
  back (split Γ A) _ = refl
  forth (split Γ A) _ = refl

module For (M : Rules) (V : Set) {J h i j} (Γ : Pair J h) (A : FamilyAt Γ i)
           (B : FamilyAt (extend Γ A) j) (f g : Section Γ (Products.functions Γ A B)) where
  open Products Γ A B using (functions; abstracts)
  open Model V using (module Both)
  Δ = extend Γ A
  Outer = Both.eq Γ functions f line g
  Inner = Both.eq Δ B (decode abstracts f) line (decode abstracts g)
  module X = Single M V (left Γ) (L A) (L B) (l f) (l g) using (step; module Path)
  module Y = Single M V (right Γ) (R A) (R B) (r f) (r g) using (step; module Path)
  open RF.For M using (each; module AtInputs)

  private
    -- Transport the comparison at every environment, then
    -- combine each environment with its function argument.
    step : ∀ u v → Iso (Witness Γ Outer u v)
      (Witness Δ Inner (encode X.step u) (encode Y.step v))
    step u v = compose (each λ x → each λ y → each λ e →
      AtInputs.steps (D A x y e) (λ a b h → D B (x , a) (y , b) (e , h))
        (fst (l f) x) (fst (r f) y) (preserves f x y e) (preserves g x y e)
        (fst u x) (fst v y))
      (iso (λ d x y e → d (fst x) (fst y) (fst e) (snd x) (snd y) (snd e))
        (λ c x y e a b h → c (x , a) (y , b) (e , h)) (λ _ → refl) (λ _ → refl))

    finish = split Δ Inner

  correspondence : Iso (Section Γ Outer) (Section Δ Inner)
  correspondence = compose (split Γ Outer)
    (compose (RF.lift (Witness Γ Outer) (Witness Δ Inner) X.step Y.step step)
      (iso (decode finish) (encode finish) (forth finish) (back finish)))

  pointwise = encode correspondence
  funext = decode correspondence

  OuterId = Both.eq Γ functions f strict g
  InnerId = Both.eq Δ B (decode abstracts f) strict (decode abstracts g)
  id-pointwise : Section Γ OuterId → Section Δ InnerId
  fst (l (id-pointwise p)) (x , a) = X.Path.point x (fst (l p) x) a
  fst (r (id-pointwise p)) (y , b) = Y.Path.point y (fst (r p) y) b
  snd (l (id-pointwise p)) α (x , a) (u , v) = map-id
    (fst ∘ snd (L functions) α x u) (fst ∘ snd (L B) α (x , a) (u , v))
    (λ h → h a) (λ _ k → k a v) (snd (l p) α x u)
  snd (r (id-pointwise p)) α (y , b) (u , v) = map-id
    (fst ∘ snd (R functions) α y u) (fst ∘ snd (R B) α (y , b) (u , v))
    (λ h → h b) (λ _ k → k b v) (snd (r p) α y u)
  preserves (id-pointwise p) =
    preserves (pointwise (Both.convert Γ functions f strict line g p))

module Refl (M : Rules) (V : Set) {J h i j} (Γ : Pair J h) (A : FamilyAt Γ i)
    (B : FamilyAt (extend Γ A) j) (f : Section Γ (Products.functions Γ A B)) where
  open Model V using (module Both)
  open Products Γ A B using (functions; abstracts)
  computes : For.id-pointwise M V Γ A B f f (Both.same Γ functions f strict) ≡
    Both.same (extend Γ A) B (decode abstracts f) strict
  computes = refl
