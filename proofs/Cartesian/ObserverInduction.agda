{-# OPTIONS --safe --without-K --two-level #-}

-- Based induction with a proof-dependent motive, in an open
-- two-run environment. The relation can itself depend on the
-- comparison of the two equality proofs.
module Cartesian.ObserverInduction where

open import Foundation
open import Cartesian.ObserverSyntax using (Equality; strict; line)
open import Cartesian.ObserverEquality using (module Model)
open import Cartesian.Paired
open import Cartesian.CallOrder using (module Extra)
open import Cartesian.Pointed using (Pointed; basepoint)
open import Cartesian.PointedEquality using (keep; other)
open import Cartesian.Relations using (based; module Induction)

private
  variable
    i j : Level

module For (V : Set) where
  open Model V using (module Row; module Both)

  private
    local : {X : Set i} (H : X → Pointed i) (x : X) (u : fst (H x)) (k : Equality)
      (C : ∀ y → x ≡ y → Set j)
      (K : ∀ y v p → fst (Row.data-at H k x u y v p) → C y p → Pointed j)
      (d : C x refl) → fst (K x u refl (Row.same H k x u) d) →
      ∀ y v p m → fst (K y v p m (based C d y p))
    local H x u strict C K d a .x .u .refl keep = a
    local H x u strict C K d _ y v p other = basepoint (K y v p other _)
    local H x u line C K d _ y v p m = basepoint (K y v p m _)

  module Based {J h i} (Γ : Pair J h) (A : FamilyAt Γ i) (a : Section Γ A) (k : Equality) where
    module W = Extra Γ A using (Δ; module W; variable₀)
    module E = Both Γ A a using (same; eq; convert)
    paths = Both.eq W.Δ (W.W.reindex A) (W.W.change A a) k W.variable₀
    context = extend W.Δ paths

    insert : ∀ b → Section Γ (E.eq k b) → Value (Π Γ (constant Γ context))
    first (insert b p) = (λ x → (x , fst (l b) x) , fst (l p) x) ,
      λ α x u → (u , snd (l b) α x u) , snd (l p) α x u
    second (insert b p) = (λ y → (y , fst (r b) y) , fst (r p) y) ,
      λ α y v → (v , snd (r b) α y v) , snd (r p) α y v
    holds (insert b p) x y e = (e , preserves b x y e) , preserves p x y e

    module Motive {j} (C : FamilyAt context j) where
      result : ∀ b → Section Γ (E.eq k b) → FamilyAt Γ j
      result b p = Change.reindex id context Γ (insert b p) C
      base = result a (E.same k)
      B = λ x y p → fst (L C) ((x , y) , p)
      D′ = λ x y p → fst (R C) ((x , y) , p)

      induct : Section Γ base → ∀ b p → Section Γ (result b p)
      fst (l (induct d b p)) x = based (B x) (fst (l d) x) (fst (l b) x) (fst (l p) x)
      fst (r (induct d b p)) y = based (D′ y) (fst (r d) y) (fst (r b) y) (fst (r p) y)
      snd (l (induct d b p)) α x u = local (snd (L A) α x u) (fst (l a) x) (snd (l a) α x u)
        k (B x) (λ y v q m → snd (L C) α ((x , y) , q) ((u , v) , m)) (fst (l d) x)
        (snd (l d) α x u) (fst (l b) x) (snd (l b) α x u) (fst (l p) x) (snd (l p) α x u)
      snd (r (induct d b p)) α y v = local (snd (R A) α y v) (fst (r a) y) (snd (r a) α y v)
        k (D′ y) (λ z w q m → snd (R C) α ((y , z) , q) ((v , w) , m)) (fst (r d) y)
        (snd (r d) α y v) (fst (r b) y) (snd (r b) α y v) (fst (r p) y) (snd (r p) α y v)
      preserves (induct d b p) x y e =
        Induction.Motive.related (D A x y e) _ _ (preserves a x y e) (B x) (D′ y)
          (λ w z h i j t → D C ((x , w) , i) ((y , z) , j) ((e , h) , t))
          (fst (l d) x) (fst (r d) y) (preserves d x y e)
          (fst (l b) x) (fst (r b) y) (preserves b x y e)
          (fst (l p) x) (fst (r p) y) (preserves p x y e)

    round : ∀ b p h → Section Γ
      (Both.eq Γ (E.eq k b) (E.convert h k b (E.convert k h b p)) line p)
    l (round b p h) = (λ _ → refl) , λ α x u _ → snd (l p) α x u
    r (round b p h) = (λ _ → refl) , λ α x u _ → snd (r p) α x u
    preserves (round b p h) x y e = refl

  module Laws {J h i} (Γ : Pair J h) (A : FamilyAt Γ i) (a : Section Γ A) where
    module E = Both Γ A a using (same; module Along)
    module I = Based Γ A a strict using (context; module Motive)
    module P = Based Γ A a line using (context; module Motive)

    strict-β : ∀ {j} (C : FamilyAt I.context j) (d : Section Γ (I.Motive.base C)) →
      I.Motive.induct C d a (E.same strict) ≡ d
    strict-β C d = refl

    weak-β : ∀ {j} (C : FamilyAt P.context j) (d : Section Γ (P.Motive.base C)) →
      Section Γ (Both.eq Γ (P.Motive.base C) (P.Motive.induct C d a (E.same line)) line d)
    l (weak-β C d) = (λ _ → refl) , λ α x u _ → snd (l d) α x u
    r (weak-β C d) = (λ _ → refl) , λ α x u _ → snd (r d) α x u
    preserves (weak-β C d) x y e = refl

    transport-β : ∀ {j} (C : FamilyAt (extend Γ A) j) (d : Section Γ (E.Along.at-term C a)) →
      Section Γ (Both.eq Γ (E.Along.at-term C a) (E.Along.move C line a (E.same line) d) line d)
    l (transport-β C d) = (λ _ → refl) , λ α x u _ → snd (l d) α x u
    r (transport-β C d) = (λ _ → refl) , λ α x u _ → snd (r d) α x u
    preserves (transport-β C d) x y e = refl
