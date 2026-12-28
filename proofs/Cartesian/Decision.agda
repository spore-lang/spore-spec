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

private
  normalize : ∀ {x y : Z} → Dec (x ≡ y) → x ≡ y → x ≡ y
  normalize (yes p) _ = p
  normalize (no n) q = abort (n q)

  unique : ∀ {x y : Z} (d : Dec (x ≡ y)) (p q : x ≡ y) → normalize d p ≡ normalize d q
  unique (yes _) p q = refl
  unique (no n) p q = abort (n p)

decided : Decide Z → IsSet Z
decided d {x} {y} p q =
  trans (sym (recover p)) (trans (cong (trans (sym loop)) (unique (d x y) p q)) (recover q))
  where
    loop = normalize (d x x) refl
    cancel : ∀ {y} (p : x ≡ y) → trans (sym p) p ≡ refl
    cancel refl = refl
    recover : ∀ {y} (e : x ≡ y) → trans (sym loop) (normalize (d x y) e) ≡ e
    recover refl = cancel loop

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

holds? : (φ : Face X) (σ : X → Dim V) → Dec (Holds φ σ)
holds? (const true) _ = yes tt
holds? (const false) _ = no (λ ())
holds? (at x b) σ = end? (σ x) b
holds? (meet p q) σ = and? (holds? p σ) (holds? q σ)
holds? (join p q) σ with holds? p σ | holds? q σ
... | yes h | _ = yes (inl h)
... | _ | yes h = yes (inr h)
... | no a | no b = no λ where
  (inl x) → a x
  (inr y) → b y

choice? : ∀ {A B : Set} → Decide A → Decide B → Decide (A ⊎ B)
choice? da db (inl a) (inl b) with da a b
... | yes p = yes (cong inl p)
... | no n = no λ e → n (cong (λ { (inl x) → x ; _ → a }) e)
choice? da db (inl _) (inr _) = no λ ()
choice? da db (inr _) (inl _) = no λ ()
choice? da db (inr a) (inr b) with db a b
... | yes p = yes (cong inr p)
... | no n = no λ e → n (cong (λ { (inr x) → x ; _ → a }) e)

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

or? : ∀ {A B : Set} → Dec A → Dec B → Dec (A ⊎ B)
or? (yes p) _ = yes (inl p)
or? (no _) (yes q) = yes (inr q)
or? (no m) (no n) = no λ where
  (inl p) → m p
  (inr q) → n q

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
