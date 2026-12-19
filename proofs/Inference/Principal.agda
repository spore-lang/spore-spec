{-# OPTIONS --safe --without-K #-}

module Inference.Principal where

open import Foundation

-- Principal types for a fragment with normalized type codes. The
-- syntax is extrinsic: uniqueness is a theorem about two derivations of
-- the same elaborated term. Conversions are explicit in the term.
data Type : Set where
  universe : ℕ → Type
  family descriptor : Type
  fibre view : ℕ → Type
  _⇾_ _⊗_ : Type → Type → Type

data Term : Set where
  var literal type-at : ℕ → Term
  abstract-over : Type → Term → Term
  pair call : Term → Term → Term
  left right : Term → Term
  F named : Term
  apply-to applied-view : ℕ → Term
  -- Select an already checked coercion or interpretation by its
  -- environment slot. It becomes an ordinary function application.
  via : ℕ → Term → Term

private
  variable
    Γ : List Type
    A B C : Type
    n : ℕ
    s t : Term

data Lookup (A : Type) : ℕ → List Type → Set where
  first : Lookup A 0 (A ∷ Γ)
  later : Lookup A n Γ → Lookup A (suc n) (B ∷ Γ)

determined : Lookup A n Γ → Lookup B n Γ → A ≡ B
determined first first = refl
determined (later i) (later j) = determined i j

infix 3 _⊢_∶_

data _⊢_∶_ (Γ : List Type) : Term → Type → Set where
  name : Lookup A n Γ → Γ ⊢ var n ∶ A
  value : Γ ⊢ literal n ∶ fibre n
  level : Γ ⊢ type-at n ∶ universe (suc n)
  lam : (A ∷ Γ) ⊢ t ∶ B → Γ ⊢ abstract-over A t ∶ (A ⇾ B)
  product : Γ ⊢ s ∶ A → Γ ⊢ t ∶ B → Γ ⊢ pair s t ∶ (A ⊗ B)
  first-of : Γ ⊢ t ∶ (A ⊗ B) → Γ ⊢ left t ∶ A
  second-of : Γ ⊢ t ∶ (A ⊗ B) → Γ ⊢ right t ∶ B
  app : Γ ⊢ s ∶ (A ⇾ B) → Γ ⊢ t ∶ A → Γ ⊢ call s t ∶ B
  constructor-at : Γ ⊢ F ∶ family
  family-member : Γ ⊢ named ∶ descriptor
  applied : Γ ⊢ apply-to n ∶ universe 0
  specialized : Γ ⊢ applied-view n ∶ view n
  coerce : Lookup (A ⇾ B) n Γ → Γ ⊢ t ∶ A → Γ ⊢ via n t ∶ B

principal : Γ ⊢ t ∶ A → Γ ⊢ t ∶ B → A ≡ B
principal (name i) (name j) = determined i j
principal value value = refl
principal level level = refl
principal (lam d) (lam e) = cong (_ ⇾_) (principal d e)
principal (product l r) (product l′ r′) = cong₂ _⊗_ (principal l l′) (principal r r′)
principal (first-of d) (first-of e) with principal d e
... | refl = refl
principal (second-of d) (second-of e) with principal d e
... | refl = refl
principal (app d _) (app e _) with principal d e
... | refl = refl
principal constructor-at constructor-at = refl
principal family-member family-member = refl
principal applied applied = refl
principal specialized specialized = refl
principal (coerce i _) (coerce j _) with determined i j
... | refl = refl

expanded : Γ ⊢ via n t ∶ B → Γ ⊢ call (var n) t ∶ B
expanded (coerce i d) = app (name i) d

applied-not-structure : ¬ (Γ ⊢ apply-to n ∶ descriptor)
applied-not-structure ()
value-not-structure : ¬ (Γ ⊢ literal n ∶ descriptor)
value-not-structure ()
non-cumulative : Γ ⊢ type-at n ∶ universe n → ⊥
non-cumulative ()

-- Assertions are checked in, and return, exactly the same environment.
-- Each may contain its own explicit conversion, but cannot install it.
Assertion = Term × Type

data Valid (Γ : List Type) : List Assertion → Set where
  end : Valid Γ []
  assert : ∀ {xs} → Γ ⊢ t ∶ A → Valid Γ xs → Valid Γ ((t , A) ∷ xs)

exchange : ∀ {a b xs} → Valid Γ (a ∷ b ∷ xs) → Valid Γ (b ∷ a ∷ xs)
exchange (assert p (assert q tail)) = assert q (assert p tail)

repeat : ∀ {a xs} → Valid Γ (a ∷ xs) → Valid Γ (a ∷ a ∷ xs)
repeat (assert p tail) = assert p (assert p tail)

eliminate : ∀ {xs} → At (t , A) xs → Valid Γ xs → Γ ⊢ t ∶ A
eliminate here (assert p _) = p
eliminate (there i) (assert _ rest) = eliminate i rest

invariant : ∀ {xs ys} → At (t , A) xs → At (t , B) ys → Valid Γ xs → Valid Γ ys → A ≡ B
invariant i j a b = principal (eliminate i a) (eliminate j b)
