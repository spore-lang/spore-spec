{-# OPTIONS --safe --without-K #-}

-- Interpret the actual contractible-fibre definition of Equiv.
-- Local maps of a pure arrow need not preserve the default marks.
module Cartesian.PointedEquiv where

open import Foundation
open import Cartesian.Pointed
open import Cartesian.PointedEquality using (lift; module Lines)
open import Cartesian.Higher using (Iso; iso; encode; decode; back; forth; module Fibre; module Globe)
open import Cartesian.ProbeFamily using (evaluate)
open import PathRules using (Rules; module Derived)

private
  variable
    i j : Level
    J : Set

-- Closed part of each construction. Its equality is intensional
-- equality in the metatheory, with no uniqueness of identity proofs.
Contr : Set i → Set i
Contr X = Σ X λ x → ∀ y → x ≡ y

Fib : {X : Set i} {Y : Set j} → (X → Y) → Y → Set (i ⊔ j)
Fib {X = X} f y = Σ X λ x → f x ≡ y

IsEquiv : {X : Set i} {Y : Set j} → (X → Y) → Set (i ⊔ j)
IsEquiv f = ∀ y → Contr (Fib f y)

Equiv : Set i → Set j → Set (i ⊔ j)
Equiv X Y = Σ (X → Y) IsEquiv

equiv : {X : Set i} {Y : Set j} → Iso X Y → Equiv X Y
equiv e = encode e , λ y → Fibre.coherent e y zero Globe.origin

identity : (X : Set i) → Equiv X X
identity X = equiv (iso id id (λ _ → refl) (λ _ → refl))

path-to-equiv : {X Y : Set i} → X ≡ Y → Equiv X Y
path-to-equiv {X = X} refl = identity X

module Props (R : Rules) where
  open Derived R using (funext)
  sides : {X : Set i} (c : Contr X) → ∀ x y (p q : x ≡ y) → p ≡ q
  sides {X = X} c x y p q =
    let a = Globe.all-orders X c (suc zero) (Globe.origin , x , y)
    in trans (sym (snd a p)) (snd a q)

  unique : {X : Set i} (c d : Contr X) → c ≡ d
  unique {X = X} c d = align d (snd c (fst d))
    where
      align : ∀ t → fst c ≡ fst t → c ≡ t
      align (._ , h) refl = cong (fst c ,_) (funext λ y → sides c (fst c) y (snd c y) (h y))
  proof : {X : Set i} {Y : Set j} (f : X → Y) (u v : IsEquiv f) → u ≡ v
  proof f u v = funext λ y → unique (u y) (v y)

constant : (A : Type J i) → Type J j → Family A j
constant A B = (λ _ → fst B) , λ α _ _ → snd B α

maps : Type J i → Type J j → Type J (i ⊔ j)
maps A B = product A (constant A B)

apply : (A : Type J i) (B : Type J j) → El (maps A B) → El A → El B
apply A B (f , h) (x , u) = f x , λ α → h α x (u α)

module Internal (V : Set) where
  open Lines V using (Path; witness)

  -- Build the predicate on one row first. These are exactly the
  -- marks contributed by a sum, a product and a Path at this row.
  private
    mark : (H : Pointed i) → Pointed i
    mark H = reset (V → fst H) (λ _ → basepoint H)

    contraction : {X : Set i} → (X → Pointed i) → Contr X → Pointed i
    contraction {X = X} H (x , p) =
      reset (Σ (fst (H x)) λ c → ∀ y → fst (H y) → fst (mark (H x)))
      (basepoint (H x) , λ y v → basepoint (mark (H x)))

  is-contr : Type J i → Type J i
  is-contr A = Contr (fst A) , λ α → contraction (snd A α)

  module Pair {J i j} (A : Type J i) (B : Type J j) where
    F = maps A B
    private
      H = snd (forget A)
      K = snd (forget B)
      part : ∀ α (f : fst F) → snd (forget F) α f →
             ∀ y → K α y → Fib f y → Pointed (i ⊔ j)
      part α f h y v (x , p) =
        reset (Σ (H α x) λ u → fst (mark (snd B α (f x))))
        (point A α x , basepoint (mark (snd B α (f x))))

    fibre : El F → El B → Type J (i ⊔ j)
    fibre (f , h) (y , v) = Fib f y , λ α → part α f (h α) y (v α)

    paths : El F → El B → Family A j
    paths (f , h) (y , v) = (λ x → f x ≡ y) , λ α x u p → mark (snd B α (f x))

    path-at : ∀ g y a → specialize A (paths g y) a ≡ Path B (apply A B g a) y
    path-at g y a = refl

    as-sum : ∀ g y → fibre g y ≡ sum A (paths g y)
    as-sum g y = refl

    test : Family F (i ⊔ j)
    test = IsEquiv , λ α f h c →
      reset (∀ y v → fst (contraction (part α f h y v) (c y)))
        (λ y v → basepoint (contraction (part α f h y v) (c y)))

    each : El F → Family B (i ⊔ j)
    each (f , h) = (Contr ∘ Fib f) , λ α y v → contraction (part α f (h α) y v)

    each-at : ∀ g y → specialize B (each g) y ≡ is-contr (fibre g y)
    each-at g y = refl

    as-product : ∀ g → specialize F test g ≡ product B (each g)
    as-product g = refl

    E = sum F test
    project : El E → El F
    project ((f , _) , u) = f , λ α → fst (u α)

    -- Any actual pure function with equivalent shared map
    -- qualifies. Keep the given local map, even when it sends
    -- a chosen point to something else.
    qualify : (f : El F) → IsEquiv (fst f) → El E
    qualify (f , h) c = (f , c) , λ α → h α , basepoint (snd test α f (h α) c)
    retains : ∀ f c → project (qualify f c) ≡ f
    retains f c = refl

    from-iso : (f : El F) (d : Iso (fst A) (fst B)) → fst f ≡ encode d → El E
    from-iso f d p = qualify f (subst IsEquiv (sym p) (snd (equiv d)))

  -- Expand the contraction as a centre followed by paths from
  -- that centre, including the local proof at each input.
  module Contract {J i} (A : Type J i) where
    all : Family A i
    all = (λ x → ∀ y → x ≡ y) , λ α x u _ →
      reset (∀ y → snd (forget A) α y → fst (mark (snd A α x))) (λ y v → basepoint (mark (snd A α x)))
    contraction-at : ∀ a → specialize A all a ≡
      product A (Cartesian.PointedEquality.Based.Lines.paths A a V)
    contraction-at a = refl
    as-pair : is-contr A ≡ sum A all
    as-pair = refl

  module Types {J i} (A B : Type J i) where
    open Pair A B using (E; project)
    P = Path (U J i) A B
    module Codes = Pair P E

    -- The map classifying a path uses transport on the shared
    -- part. The local output is available at the target. Below
    -- we compare it to coercion on the actual fresh-name cube.
    to-equiv : El (maps P E)
    to-equiv = lift (maps P E) path-to-equiv
    forward : El P → El E
    forward = apply P E to-equiv
    transport : El P → El A → El B
    transport p = apply A B (project (forward p))

    module Given (univalence : IsEquiv (path-to-equiv {X = fst A} {fst B})) where
      -- The path-to-equivalence map itself has internally
      -- contractible fibres. No point-preservation premise.
      univalent : El (specialize (maps P E) Codes.test to-equiv)
      univalent = lift (specialize (maps P E) Codes.test to-equiv) univalence

      inverse : fst E → fst P
      inverse e = fst (fst (univalence e))

      to-path : El (maps E P)
      -- On an interior probe Glue has the data of B. Express it
      -- over the source shared type, as required by Path.
      to-path = inverse , λ α e _ _ →
        subst (λ X → X → Pointed i) (sym (inverse e)) (snd B α)
      ua : El E → El P
      ua = apply E P to-path
      private
        right : ∀ e → path-to-equiv (inverse e) ≡ e
        right e = snd (fst (univalence e))
        left : ∀ p → inverse (path-to-equiv p) ≡ p
        left p = cong fst (snd (univalence (path-to-equiv p)) (p , refl))

      round-equiv : ∀ e → El (Path E (forward (ua e)) e)
      round-equiv e = witness E (forward (ua e)) e (right (fst e))
      round-path : ∀ p → El (Path P (ua (forward p)) p)
      round-path p = witness P (ua (forward p)) p (left (fst p))
      compute : ∀ e x → El (Path B (transport (ua e) x) (apply A B (project e) x))
      compute e x = witness B (transport (ua e) x) (apply A B (project e) x)
        (cong (λ q → fst q (fst x)) (right (fst e)))
