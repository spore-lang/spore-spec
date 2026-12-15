{-# OPTIONS --safe --without-K #-}

module Views.Families where

open import Foundation
open import PathRules using (Rules; module Derived)
open import Inference.Interpretation using (Declaration; annotation; rule; inferred; body)

record Monoid (A : Set) : Set where
  field
    unit : A
    mul : A → A → A
    left : (a : A) → mul unit a ≡ a
    right : (a : A) → mul a unit ≡ a
    assoc : (a b c : A) → mul (mul a b) c ≡ mul a (mul b c)
open Monoid

-- Being able to project the same carrier does not establish equality
-- of structures. Nor does the carrier determine how to select a unit.
Structure = Σ Set Monoid

carrier : Declaration Structure annotation
carrier = rule inferred fst

and or : Monoid Bool
unit and = true
mul and true b = b
mul and false b = false
left and b = refl
right and false = refl
right and true = refl
assoc and true b c = refl
assoc and false b c = refl

unit or = false
mul or true b = true
mul or false b = b
left or b = refl
right or false = refl
right or true = refl
assoc or true b c = refl
assoc or false b c = refl

same-carrier : body carrier (Bool , and) ≡ body carrier (Bool , or)
same-carrier = refl

different : ¬ (and ≡ or)
different p with cong unit p
... | ()

-- An arbitrary hom is not an Agda function. Only the named category
-- of small sets has application as its composition operation.
record Category (o h : Level) : Set (lsuc (o ⊔ h)) where
  field
    Obj : Set o
    Hom : Obj → Obj → Set h
    ident : ∀ {A} → Hom A A
    compose : ∀ {A B C} → Hom B C → Hom A B → Hom A C
    id-left : ∀ {A B} (f : Hom A B) → compose ident f ≡ f
    id-right : ∀ {A B} (f : Hom A B) → compose f ident ≡ f
    associative : ∀ {A B C D} (f : Hom C D) (g : Hom B C) (h : Hom A B) →
                  compose (compose f g) h ≡ compose f (compose g h)
open Category

types : Category (lsuc lzero) lzero
Obj types = Set
Hom types A B = A → B
ident types = id
compose types = _∘_
id-left types f = refl
id-right types f = refl
associative types f g h = refl

one-object : ∀ {A} → Monoid A → Category lzero lzero
Obj (one-object M) = ⊤
Hom (one-object {A} M) _ _ = A
ident (one-object M) = unit M
compose (one-object M) = mul M
id-left (one-object M) = left M
id-right (one-object M) = right M
associative (one-object M) = assoc M

record Functor {i j k ℓ} (C : Category i j) (D : Category k ℓ) : Set (i ⊔ j ⊔ k ⊔ ℓ) where
  field
    obj : Obj C → Obj D
    act : ∀ {A B} → Hom C A B → Hom D (obj A) (obj B)
    preserves-id : ∀ {A} → act (ident C {A}) ≡ ident D
    preserves-compose : ∀ {A B X} (g : Hom C B X) (f : Hom C A B) →
                        act (compose C g f) ≡ compose D (act g) (act f)
open Functor

record Monad : Set₁ where
  field
    base : Functor types types
  F = obj base
  field
    pure : ∀ {A} → A → F A
    bind : ∀ {A B} → F A → (A → F B) → F B
    return-left : ∀ {A B} (a : A) (f : A → F B) → bind (pure a) f ≡ f a
    return-right : ∀ {A} (m : F A) → bind m pure ≡ m
    sequential : ∀ {A B C} (m : F A) (f : A → F B) (g : B → F C) →
                 bind (bind m f) g ≡ bind m (λ a → bind (f a) g)
    map-law : ∀ {A B} (m : F A) (f : A → B) → act base f m ≡ bind m (pure ∘ f)
open Monad

data Option (A : Set) : Set where
  none : Option A
  some : A → Option A

map-option : ∀ {A B} → (A → B) → Option A → Option B
map-option f none = none
map-option f (some a) = some (f a)

module Named (R : Rules) where
  open Derived R using (funext)

  option-functor : Functor types types
  obj option-functor = Option
  act option-functor = map-option
  preserves-id option-functor = funext λ { none → refl ; (some a) → refl }
  preserves-compose option-functor g f = funext λ { none → refl ; (some a) → refl }

  option-monad : Monad
  base option-monad = option-functor
  pure option-monad = some
  bind option-monad none f = none
  bind option-monad (some a) f = f a
  return-left option-monad a f = refl
  return-right option-monad none = refl
  return-right option-monad (some a) = refl
  sequential option-monad none f g = refl
  sequential option-monad (some a) f g = refl
  map-law option-monad none f = refl
  map-law option-monad (some a) f = refl

  view : (A : Set) → Set
  view A = F option-monad A

  applied : (A : Set) → view A ≡ Option A
  applied A = refl

  -- A single fixed carrier cannot play the role of Option at all
  -- arguments. Distinguish the two fibres by their number of values.
  singleton : (x y : Option ⊥) → x ≡ y
  singleton none none = refl

  impossible : ¬ ((A : Set) → Option ⊥ ≡ Option A)
  impossible p with subst (λ X → (x y : X) → x ≡ y) (p ⊤) singleton none (some tt)
  ... | ()
