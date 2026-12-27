{-# OPTIONS --safe --without-K --two-level #-}

-- The open versions of Id and Path. Work at the current reading,
-- without extending a local value to a table of all readings.
module Cartesian.ObserverEquality where

open import Foundation
open import Cartesian.ObserverSyntax using (Equality; strict; line)
open import Cartesian.Paired hiding (fibre)
import Cartesian.Paired as Paired
open import Cartesian.PairedEquality using (module From)
open import Cartesian.Pointed using (Type; Family; Pointed; basepoint; reset; sum)
open import Cartesian.PointedEquality using (Mark; keep; other)
open import Cartesian.OpenProducts using (Term)
open import Cartesian.CallOrder using (module Extra)
open import Cartesian.Relations using (Rel; over; Displayed)

private
  variable
    h i j : Level
    J : Set

module Model (V : Set) where
  module Row {i} {X : Set i} (H : X → Pointed i) where
    F = fst ∘ H
    data-at : Equality → ∀ x → F x → ∀ y → F y → x ≡ y → Pointed i
    data-at strict x u y v p = reset (Mark F x u y v p) other
    data-at line x u y v p = reset (V → F x) (λ _ → basepoint (H x))

    same : ∀ k x u → fst (data-at k x u x u refl)
    same strict x u = keep
    same line x u = λ _ → u

    convert : ∀ k h x u y v p → fst (data-at k x u y v p) → fst (data-at h x u y v p)
    convert strict strict x u y v p m = m
    convert line line x u y v p m = m
    convert line strict x u y v p _ = other
    convert strict line x u .x .u .refl keep = λ _ → u
    convert strict line x u y v p other = λ _ → basepoint (H x)

    module Along {j} (B : X → Set j) (K : ∀ x → F x → B x → Pointed j) where
      move : ∀ k x u y v p → fst (data-at k x u y v p) →
             ∀ z → fst (K x u z) → fst (K y v (subst B p z))
      move strict x u .x .u .refl keep z w = w
      move strict x u y v p other z _ = basepoint (K y v _)
      move line x u y v p _ z _ = basepoint (K y v _)

  module One {J h i} (Γ : Type J h) (A : Family Γ i) (a : Term Γ A) where
    H = snd A
    eq : Equality → Term Γ A → Family Γ i
    eq k b = (λ x → fst a x ≡ fst b x) , λ α x u →
      Row.data-at (H α x u) k (fst a x) (snd a α x u) (fst b x) (snd b α x u)

    same : ∀ k → Term Γ (eq k a)
    same k = (λ _ → refl) , λ α x u → Row.same (H α x u) k (fst a x) (snd a α x u)
    convert : ∀ k h b → Term Γ (eq k b) → Term Γ (eq h b)
    convert k h b p = fst p , λ α x u →
      Row.convert (H α x u) k h _ (snd a α x u) _ (snd b α x u) (fst p x) (snd p α x u)

    module Along {j} (C : Family (sum Γ A) j) where
      fibre : Term Γ A → Family Γ j
      fibre b = (λ x → fst C (x , fst b x)) , λ α x u → snd C α (x , fst b x) (u , snd b α x u)
      B = λ x y → fst C (x , y)
      move : ∀ k b → Term Γ (eq k b) → Term Γ (fibre a) → Term Γ (fibre b)
      fst (move k b p z) x = subst (B x) (fst p x) (fst z x)
      snd (move k b p z) α x u =
        Row.Along.move (H α x u) (B x) (λ y v → snd C α (x , y) (u , v)) k
          (fst a x) (snd a α x u) (fst b x) (snd b α x u) (fst p x) (snd p α x u)
          (fst z x) (snd z α x u)

  private
    related : ∀ {X Y : Set i} {B : X → Set j} {C : Y → Set j}
        (R : Rel X Y) (T : Displayed R B C) {x x′ y y′} {a : R x y} {b : R x′ y′}
        (p : x ≡ x′) (q : y ≡ y′) → over R a b p q →
        ∀ u v → T x y a u v → T x′ y′ b (subst B p u) (subst C q v)
    related R T refl refl refl u v e = e

  module Both {J h i} (Γ : Pair J h) (A : FamilyAt Γ i) (a : Section Γ A) where
    module X = One (left Γ) (L A) (l a) using (eq; same; convert; module Along)
    module Y = One (right Γ) (R A) (r a) using (eq; same; convert; module Along)
    eq : Equality → Section Γ A → FamilyAt Γ i
    eq k b = family (X.eq k (l b)) (Y.eq k (r b))
      (λ x y p → over (D A x y p) (preserves a x y p) (preserves b x y p))
    same : ∀ k → Section Γ (eq k a)
    same k = section (X.same k) (Y.same k) (λ _ _ _ → refl)
    convert : ∀ k h b → Section Γ (eq k b) → Section Γ (eq h b)
    convert k h b p = section (X.convert k h (l b) (l p)) (Y.convert k h (r b) (r p)) (preserves p)

    -- Agree with the codes and actual reflexivity witnesses of
    -- the closed theory, including all local marks.
    module AtEnv (γ : Value Γ) where
      eval = at Γ A
      P = Paired.fibre Γ A γ
      module F = From V P (eval a γ) using (Id; Path; same; constant-path)
      id-code : ∀ b → Paired.fibre Γ (eq strict b) γ ≡ F.Id (eval b γ)
      id-code b = refl
      path-code : ∀ b → Paired.fibre Γ (eq line b) γ ≡ F.Path (eval b γ)
      path-code b = refl
      strict-refl : at Γ (eq strict a) (same strict) γ ≡ F.same
      strict-refl = refl
      path-refl : at Γ (eq line a) (same line) γ ≡ F.constant-path
      path-refl = refl

    module Along {j} (C : FamilyAt (extend Γ A) j) where
      at-term : Section Γ A → FamilyAt Γ j
      at-term b = Change.reindex id (extend Γ A) Γ (Extra.insert Γ A b) C
      move : ∀ k b → Section Γ (eq k b) → Section Γ (at-term a) → Section Γ (at-term b)
      l (move k b p z) = X.Along.move (L C) k (l b) (l p) (l z)
      r (move k b p z) = Y.Along.move (R C) k (r b) (r p) (r z)
      preserves (move k b p z) x y h =
        related {B = X.Along.B (L C) x} {C = Y.Along.B (R C) y}
          (D A x y h) (λ u v e → D C (x , u) (y , v) (h , e))
          {a = preserves a x y h} {b = preserves b x y h}
          (fst (l p) x) (fst (r p) y) (preserves p x y h)
          (fst (l z) x) (fst (r z) y) (preserves z x y h)

      strict-β : ∀ z → move strict a (same strict) z ≡ z
      strict-β z = refl
