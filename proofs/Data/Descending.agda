{-# OPTIONS --safe --without-K #-}

-- Accessibility of finite descending sequences in which every new
-- point has a link back to *each* earlier point. Store the actual
-- links. In particular the relation need not be decidable.
module Data.Descending where

open import Foundation
open import Data.WellFounded using (WF; Acc; below)

private
  variable
    A B : Set
    R S : A → A → Set
    T : B → B → Set
    U V : A → Set
    W : B → Set

total : (A : Set) → A → Set
total A _ = ⊤

data Finite {A : Set} (R : A → A → Set) : (A → Set) → Set₁ where
  step : ∀ {U} → ((x : A) → U x → Finite R (λ y → U y × R y x)) → Finite R U

restrict : (∀ {x} → V x → U x) → Finite R U → Finite R V
restrict sub (step f) = step λ x h →
  restrict (λ { (v , link) → sub v , link }) (f x (sub h))

pullback : (f : A → B) → (∀ {x y} → U x → U y → R y x → T (f y) (f x)) →
  (∀ {x} → U x → W (f x)) → Finite T W → Finite R U
pullback f mono sub (step g) = step λ x u →
  pullback f (λ v w → mono (fst v) (fst w)) (λ { (v , p) → sub v , mono u v p }) (g (f x) (sub u))

-- A finite union of supports for one relation.
union : Finite R U → Finite R V → Finite R (λ x → U x ⊎ V x)
union {R = R} {U = U} (step f) = right
  where
  right : ∀ {V} → Finite R V → Finite R (λ x → U x ⊎ V x)
  right (step g) = step λ where
    x (inl u) → restrict (λ where (inl a , p) → inl (a , p)
                                  (inr b , _) → inr b)
                         (union (f x u) (step g))
    x (inr v) → restrict (λ where (inl a , _) → inl a
                                  (inr b , p) → inr (b , p))
                         (right (g x v))

-- A finite union of relations. Partition the remaining support by
-- the colour of the link to the new point. On each side precisely
-- that colour's accessibility proof has become smaller.
either : Finite R U → Finite S V → Finite (λ y x → R y x ⊎ S y x) (λ x → U x × V x)
either {R = R} {U = U} {S = S} (step f) = right
  where
  right : ∀ {V} → Finite S V → Finite (λ y x → R y x ⊎ S y x) (λ x → U x × V x)
  right {V} (step g) = step λ x uv → cut x (fst uv) (snd uv)
    where
    cut : ∀ x → U x → V x → Finite (λ y z → R y z ⊎ S y z) (λ y → (U y × V y) × (R y x ⊎ S y x))
    cut x u v = restrict (λ where ((a , b) , inl p) → inl ((a , p) , b)
                                  ((a , b) , inr q) → inr (a , b , q))
      (union (either (f x u) (step g)) (right (g x v)))

from-wf : ∀ {A} {R : A → A → Set} → WF R → Finite R (total A)
from-wf {R = R} wf = step λ x _ → extend x (wf x) (λ { (_ , p) → p })
  where
  extend : ∀ {U} x → Acc R x → (∀ {y} → U y → R y x) → Finite R U
  extend x (below f) sub = step λ y u → extend y (f y (sub u)) (λ { (_ , p) → p })

-- A transitive relation turns every descending sequence into one
-- with links to the entire prefix.
accessible : ∀ {A} {S R : A → A → Set} → (∀ {x y z} → S y x → S z y → S z x) →
             (∀ {x y} → S y x → R y x) → Finite R (total A) → WF S
accessible {S = S} {R = R} compose link finite x = go finite x tt (λ _ → tt)
  where
  go : ∀ {U} → Finite R U → ∀ x → U x → (∀ {y} → S y x → U y) → Acc S x
  go (step f) x u all = below λ y p →
    go (f x u) y (all p , link p)
       (λ q → all (compose p q) , link (compose p q))

module Family {I A : Set} (P : I → A → A → Set) where
  Any : List I → A → A → Set
  Any is y x = Σ I λ i → At i is × P i y x

  finite : ∀ is → (∀ i → At i is → WF (P i)) → Finite (Any is) (total A)
  finite [] _ = step λ x _ → step λ where _ (_ , i , () , _)
  finite (i ∷ is) wf = pullback id cut (λ _ → tt , tt)
    (either (from-wf (wf i here)) (finite is (λ j p → wf j (there p))))
    where
    cut : ∀ {x y} → ⊤ → ⊤ → Any (i ∷ is) y x → P i y x ⊎ Any is y x
    cut _ _ (_ , here , p) = inl p
    cut _ _ (j , there q , p) = inr (j , q , p)

-- A fixed positive number of steps is enough to prove descent.
module Blocks {A : Set} (R : A → A → Set) where
  repeat : ℕ → A → A → Set
  repeat zero y x = R y x
  repeat (suc k) y x = Σ A λ z → R z x × repeat k y z

  private
    stretch : ∀ k x → (∀ y → repeat k y x → Acc R y) → Acc R x
    stretch zero x f = below f
    stretch (suc k) x f = below λ z r → stretch k z (λ y p → f y (z , r , p))

  reduce : ∀ k → WF (repeat k) → WF R
  reduce k wf x = go x (wf x)
    where
    go : ∀ z → Acc (repeat k) z → Acc R z
    go z (below f) = stretch k z (λ y p → go y (f y p))
