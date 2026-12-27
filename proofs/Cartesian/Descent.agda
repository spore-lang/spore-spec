{-# OPTIONS --safe --without-K #-}

-- A presentation by cells and equations. Two incident cells can
-- have different types. They are compared in a common face.
module Cartesian.Descent where

open import Foundation
open import Cartesian.Container using (IsSet; pair-set; module SetRules)
open import PathRules using (Rules; module Derived)

record Graph (i : Level) : Set (lsuc i) where
  field
    Vertex : Set i
    Edge : Vertex → Vertex → Set i
open Graph public

record Connected {i} (G : Graph i) : Set (lsuc lzero ⊔ i) where
  field
    root : Vertex G
    join : {U : Set} (f : Vertex G → U) →
           (∀ {a b} → Edge G a b → f a ≡ f b) → ∀ a → f a ≡ f root
open Connected public

record Diagram {i} (G : Graph i) (j : Level) : Set (i ⊔ lsuc j) where
  field
    Obj : Vertex G → Set j
    Face : ∀ {a b} → Edge G a b → Set j
    out : ∀ {a b} (e : Edge G a b) → Obj a → Face e
    into : ∀ {a b} (e : Edge G a b) → Obj b → Face e

  Compatible : (∀ a → Obj a) → Set (i ⊔ j)
  Compatible f = ∀ a b (e : Edge G a b) → out e (f a) ≡ into e (f b)

  Limit : Set (i ⊔ j)
  Limit = Σ (∀ a → Obj a) Compatible
open Diagram public

record Concrete {i j} {G : Graph i} (D : Diagram G j) : Set (i ⊔ j) where
  field
    objects : ∀ a → IsSet (Obj D a)
    faces : ∀ {a b} (e : Edge G a b) → IsSet (Face D e)
open Concrete public

module Sets (R : Rules) where
  open Derived R using (funext)
  open SetRules R public

  module For {i j} {G : Graph i} {D : Diagram G j} (c : Concrete D) where
    unique : ∀ {f} (p q : Compatible D f) → p ≡ q
    unique p q = funext λ a → funext λ b → funext λ e → faces c e _ _

    ext : ∀ {p q : Limit D} → (∀ a → fst p a ≡ fst q a) → p ≡ q
    ext {p} {q} h = pack p q (funext h)
      where
        pack : ∀ (x y : Limit D) → fst x ≡ fst y → x ≡ y
        pack (f , p) (.f , q) refl = cong (f ,_) (unique p q)

    small : IsSet (Limit D)
    small = pair-set (pi (objects c)) λ _ → prop unique
