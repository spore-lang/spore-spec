{-# OPTIONS --safe --without-K #-}

-- A Tarski universe in each level. A point is required in the
-- local data *over* each shared value. Empty types stay empty,
-- and no point of the shared type can be extracted.
module Cartesian.Pointed where

open import Foundation
open import Cartesian.Container using (IsSet)
open import Cartesian.ProbeTypes using (Code; Value; Hom; family; pi)
open import Cartesian.ProbeFamily using (Result)
open import Cartesian.ProbeContext using (extend)
open import Cartesian.ProbeArrow using (module Interpretation)
open import Cartesian.Higher using (Iso; iso)
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules)

private
  variable
    J V : Set
    i j : Level

data Unit (i : Level) : Set i where
  star : Unit i

-- The free homogeneous case has an existing reading to act on.
-- Require it to fix the output of free coercion. Then the derived
-- dependent composition and direct filling agree off the boundary.
Structure : Set i → Set i
Structure X = Σ X λ x → Σ (X → X) λ f → f x ≡ x

Pointed : ∀ i → Set (lsuc i)
Pointed i = Σ (Set i) Structure

basepoint : (H : Pointed i) → fst H
basepoint H = fst (snd H)

homogeneous : (H : Pointed i) → fst H → fst H
homogeneous H = fst (snd (snd H))

at-point : (H : Pointed i) → homogeneous H (basepoint H) ≡ basepoint H
at-point H = snd (snd (snd H))

reset : (X : Set i) → X → Pointed i
reset X x = X , x , (λ _ → x) , refl

retain : (X : Set i) → X → Pointed i
retain X x = X , x , id , refl

Type : Set → ∀ i → Set (lsuc i)
Type J i = Σ (Set i) λ Z → J → Z → Pointed i

forget : Type J i → Code J i
forget (Z , H) = Z , λ α z → fst (H α z)

El : Type J i → Set i
El A = Value (forget A)

point : (A : Type J i) → ∀ α z → snd (forget A) α z
point A α z = basepoint (snd A α z)

U : ∀ J i → Type J (lsuc i)
U J i = Set i , λ _ Z → retain (Z → Pointed i) (λ _ → reset (Unit i) star)

codes : ∀ J i → Iso (El (U J i)) (Type J i)
codes J i = iso id id (λ _ → refl) (λ _ → refl)

-- A displayed type is precisely a map to the same universe.
Family : Type J i → ∀ j → Set (i ⊔ lsuc j)
Family {J} A j = Hom (forget A) (forget (U J j))

data-at : (A : Type J i) → Family A j → family (forget A) j
data-at A (B , K) = B , λ α x y b → fst (K α x y b)

specialize : (A : Type J i) → Family A j → El A → Type J j
specialize A (B , K) (x , h) = B x , λ α → K α x (h α)

computes : (A : Type J i) (D : Family A j) (a : El A) →
  El (specialize A D a) ≡ Result (forget A) (data-at A D) a
computes A D a = refl

-- Neither operation changes the local types of the earlier
-- interpretation. Choose constant homogeneous action here.
paired : (H : Pointed i) → (fst H → Pointed j) → Pointed (i ⊔ j)
paired H K = reset (Σ (fst H) (fst ∘ K)) (basepoint H , basepoint (K (basepoint H)))

sum : (A : Type J i) → Family A j → Type J (i ⊔ j)
sum A D = fst T , λ α p → paired (snd A α (fst p)) (λ y → snd D α (fst p) y (snd p))
  where T = extend (forget A) (data-at A D)

product : (A : Type J i) → Family A j → Type J (i ⊔ j)
product A D = fst T , λ α f → reset (snd T α f) (λ x y → basepoint (snd D α x y (f x)))
  where T = pi (forget A) (data-at A D)

module Runtime (R : Rules) (S : Signature) (s : IsSet (Command S)) where
  module P = Interpretation R S s using (arrow; protected; module Product)

  -- For a given tree, supply local marks just at return leaves.
  -- A silent or infinite branch never needs a value of B.
  protected : (A : Type J i) → Family A j → Family A j
  protected A D = fst T , λ α x y t → reset (snd T α x y t) (λ l → basepoint (snd D α x y (snd t l)))
    where T = P.protected (forget A) (data-at A D)

  arrow : (A : Type J i) → Family A j → Type J (i ⊔ j)
  arrow A D = product A (protected A D)

  rebuild : (A : Type J i) (D : Family A j) →
    forget (arrow A D) ≡ P.arrow (forget A) (data-at A D)
  rebuild A D = refl

  module With {J i j} (A : Type J i) (D : Family A j) where
    open P.Product (forget A) (data-at A D) public using
      (abstraction; call; silent; quiet; no-force; module Given; module Higher)

-- These substitution equations hold before any choice of
-- comparison paths, for arbitrary maps of indices.
pull : (V → J) → Type J i → Type V i
pull f (Z , H) = Z , (H ∘ f)

pull-family : (f : V → J) (A : Type J i) → Family A j → Family (pull f A) j
pull-family f A (B , K) = B , λ α → K (f α)

module Change {J V i j} (f : V → J) (A : Type J i) (D : Family A j) where
  A′ = pull f A
  D′ = pull-family f A D
  pair : pull f (sum A D) ≡ sum A′ D′
  pair = refl
  function : pull f (product A D) ≡ product A′ D′
  function = refl
  universe : pull f (U J i) ≡ U V i
  universe = refl
  module Effect (R : Rules) (S : Signature) (s : IsSet (Command S)) where
    open Runtime R S s using (arrow)
    arrow-code : pull f (arrow A D) ≡ arrow A′ D′
    arrow-code = refl
