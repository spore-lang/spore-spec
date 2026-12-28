{-# OPTIONS --safe --without-K #-}

-- Decide a face at one actual assignment. There is no need to
-- normalize a cover or to compare the original coordinate names.
module Cartesian.Decision where

open import Foundation
open import Cartesian.Faces
open import Cartesian.Container using (IsSet)

private
  variable
    X V : Set
    i : Level
    Z : Set i

Decide : Set i → Set i
Decide X = (a b : X) → Dec (a ≡ b)

decided : Decide Z → IsSet Z
decided d {x} {y} = DecidableEquality.paths _ d x y

bool? : Decide Bool
bool? false false = yes refl
bool? false true = no λ ()
bool? true false = no λ ()
bool? true true = yes refl

end? : (r : Dim V) (b : Bool) → Dec (r ≡ end b)
end? (var x) b = no (λ ())
end? (end false) false = yes refl
end? (end false) true = no (λ ())
end? (end true) false = no (λ ())
end? (end true) true = yes refl

and? : ∀ {A B : Set} → Dec A → Dec B → Dec (A × B)
and? (yes p) (yes q) = yes (p , q)
and? (no n) _ = no (n ∘ fst)
and? _ (no n) = no (n ∘ snd)

or? : ∀ {A B : Set} → Dec A → Dec B → Dec (A ⊎ B)
or? (yes p) _ = yes (inl p)
or? (no _) (yes q) = yes (inr q)
or? (no m) (no n) = no λ where
  (inl p) → m p
  (inr q) → n q

holds? : (φ : Face X) (σ : X → Dim V) → Dec (Holds φ σ)
holds? (const true) _ = yes tt
holds? (const false) _ = no (λ ())
holds? (at x b) σ = end? (σ x) b
holds? (meet p q) σ = and? (holds? p σ) (holds? q σ)
holds? (join p q) σ = or? (holds? p σ) (holds? q σ)

choice? : ∀ {A B : Set} → Decide A → Decide B → Decide (A ⊎ B)
choice? da db (inl a) (inl b) with da a b
... | yes p = yes (cong inl p)
... | no n = no λ e → n (cong (λ { (inl x) → x ; _ → a }) e)
choice? da db (inl _) (inr _) = no λ ()
choice? da db (inr _) (inl _) = no λ ()
choice? da db (inr a) (inr b) with db a b
... | yes p = yes (cong inr p)
... | no n = no (n ∘ inr-injective)

block : ∀ {I V} → Decide I → Decide V → Decide (I +ᵈ V)
block di eq (bound a) (bound b) with di a b
... | yes p = yes (cong bound p)
... | no n = no λ p → n (cong (λ { (free _) → a ; (bound x) → x }) p)
block di eq (bound _) (free _) = no λ ()
block di eq (free _) (bound _) = no λ ()
block di eq (free a) (free b) with eq a b
... | yes p = yes (cong free p)
... | no n = no λ p → n (cong (λ { (bound _) → a ; (free x) → x }) p)

under : ∀ {V} → Decide V → Decide (⊤ +ᵈ V)
under = block (λ _ _ → yes refl)

-- Both face checking and source elaboration return constructive
-- failures. Examples can inspect either branch by computation.
module Verdict {i j} (Valid : Set i) (Failure : Set j) (reject : Failure → ¬ Valid) where
  Result = Valid ⊎ Failure
  Pass : Result → Set
  Pass (inl _) = ⊤
  Pass (inr _) = ⊥
  passes : ∀ r → Valid → Pass r
  passes (inl _) _ = tt
  passes (inr bad) v = abort (reject bad v)
  accept : ∀ r → Pass r → Valid
  accept (inl ok) _ = ok
  accept (inr _) n = abort n
  failure : ∀ r → ¬ Pass r → Failure
  failure (inl _) n = abort (n tt)
  failure (inr conflict) _ = conflict
  rejects : ∀ r → ¬ Pass r → ¬ Valid
  rejects r n = reject (failure r n)

module Test {U : Set} (eq : Decide U) where
  private
    inject : ∀ {x y : U} → var x ≡ var y → x ≡ y
    inject {x} p = cong read p
      where
        read : Dim U → U
        read (var y) = y
        read (end _) = x

  coord? : Decide (Dim U)
  coord? t (end b) = end? t b
  coord? (end _) (var _) = no λ ()
  coord? (var x) (var y) with eq x y
  ... | yes p = yes (cong var p)
  ... | no n = no (n ∘ inject)

  active? : ∀ φ (ρ : X → Dim U) → Dec (Active φ ρ)
  active? (surface a) ρ = holds? a ρ
  active? (diagonal r s) ρ = coord? (act-dim ρ r) (act-dim ρ s)
  active? (both a b) ρ = and? (active? a ρ) (active? b ρ)
  active? (either a b) ρ = or? (active? a ρ) (active? b ρ)
