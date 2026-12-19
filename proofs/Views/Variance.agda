{-# OPTIONS --safe --without-K #-}

module Views.Variance where

open import Foundation
open import PathRules using (Rules; module Derived)

-- A slot is accessible by an oriented map. Using a parameter under
-- an input reverses the orientation. There is no constructor for passing
-- the parameter to an arbitrary (unmarked, invariant) type constructor.
data Sign : Set where positive negative : Sign

flip : Sign → Sign
flip positive = negative
flip negative = positive

data Form (i : Level) : Sign → Set (lsuc i) where
  hole : Form i positive
  closed : ∀ {s} → Set i → Form i s
  pair either : ∀ {s} → Form i s → Form i s → Form i s
  arrow : ∀ {s} → Form i (flip s) → Form i s → Form i s
  list : ∀ {s} → Form i s → Form i s

private
  variable
    i j k ℓ : Level
    s : Sign
    A B C : Set i

denote : Form i s → Set i → Set i
denote hole X = X
denote (closed A) X = A
denote (pair P Q) X = denote P X × denote Q X
denote (either P Q) X = denote P X ⊎ denote Q X
denote (arrow P Q) X = denote P X → denote Q X
denote (list P) X = List (denote P X)

Direction : Sign → Set i → Set i → Set i
Direction positive A B = A → B
Direction negative A B = B → A

contra : (s : Sign) → Direction s A B → Direction (flip s) B A
contra positive f = f
contra negative f = f

lift : (P : Form i s) → Direction s A B → denote P A → denote P B
lift hole f x = f x
lift (closed _) f x = x
lift (pair P Q) f (x , y) = lift P f x , lift Q f y
lift (either P Q) f (inl x) = inl (lift P f x)
lift (either P Q) f (inr y) = inr (lift Q f y)
lift {s = s} (arrow P Q) f h = lift Q f ∘ (h ∘ lift P (contra s f))
lift (list P) f = map (lift P f)

compose : (s : Sign) → Direction s A B → Direction s B C → Direction s A C
compose positive f g = g ∘ f
compose negative f g = f ∘ g

-- Unmarked constructors can only be reindexed along equality.
invariant : (F : Set i → Set j) → A ≡ B → F A → F B
invariant F e = subst F e

map-compose : {X Y Z : Set i} (f : X → Y) (g : Y → Z) (h : X → Z) →
              ((x : X) → g (f x) ≡ h x) → (xs : List X) → map g (map f xs) ≡ map h xs
map-compose f g h eq [] = refl
map-compose f g h eq (x ∷ xs) = cong₂ _∷_ (eq x) (map-compose f g h eq xs)

module Composition (R : Rules) where
  open Derived R using (funext)

  lift-compose : (P : Form i s) (f : Direction s A B) (g : Direction s B C) (x : denote P A) →
                 lift P g (lift P f x) ≡ lift P (compose s f g) x
  lift-compose hole f g x = refl
  lift-compose (closed _) f g x = refl
  lift-compose (pair P Q) f g (x , y) =
    cong₂ _,_ (lift-compose P f g x) (lift-compose Q f g y)
  lift-compose (either P Q) f g (inl x) = cong inl (lift-compose P f g x)
  lift-compose (either P Q) f g (inr x) = cong inr (lift-compose Q f g x)
  lift-compose {s = positive} (arrow P Q) f g h =
    funext λ y → trans (lift-compose Q f g (h (lift P f (lift P g y))))
                       (cong (lift Q (g ∘ f) ∘ h) (lift-compose P g f y))
  lift-compose {s = negative} (arrow P Q) f g h =
    funext λ y → trans (lift-compose Q f g (h (lift P f (lift P g y))))
                       (cong (lift Q (f ∘ g) ∘ h) (lift-compose P g f y))
  lift-compose (list P) f g xs = map-compose _ _ _ (lift-compose P f g) xs

  -- Two input positions give a positive occurrence. The proof compares
  -- the results at each observable input and never compares closures.
  double-negative : (A : Set i) → Form i positive
  double-negative X = arrow (arrow hole (closed X)) (closed X)

-- For dependent components the later coercion sees the actual earlier
-- value. The dependency is visible in the types of pre and post.
module Dependent {i j k ℓ} {X : Set i} {Y : Set j}
                 (P : X → Set k) (Q : Y → Set ℓ) where
  product : (f : X → Y) → ((x : X) → P x → Q (f x)) → Σ X P → Σ Y Q
  product f g (x , p) = f x , g x p

  function : (pre : Y → X) → ((y : Y) → P (pre y) → Q y) →
             ((x : X) → P x) → (y : Y) → Q y
  function pre post h y = post y (h (pre y))

  product-base : (f : X → Y) (g : (x : X) → P x → Q (f x)) (v : Σ X P) →
                 fst (product f g v) ≡ f (fst v)
  product-base f g v = refl

  product-evidence : (f : X → Y) (g : (x : X) → P x → Q (f x)) (v : Σ X P) →
                     snd (product f g v) ≡ g (fst v) (snd v)
  product-evidence f g v = refl
