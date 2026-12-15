{-# OPTIONS --safe --without-K #-}

module Effects.Projection where

open import Foundation
open import Effects.Tree
open import Effects.Rows using (Route; route; send; replies; compose; cast-compose)
import Effects.Activation as Activation

-- Map a reply-preserving command route and a result conversion together.
-- This makes it possible to change the representation of a callback
-- returned by a callback, including after any number of suspensions.
private
  variable
    i j k l : Level
    S T U : Signature
    A : Set i
    B : Set j
    C : Set k

project : Route S T → (A → B) → Tree S A → Tree T B
project f g (done x) = done (g x)
project f g (ask q k) = ask (send f q) λ r → project f g (k (cast (replies f q) r))

fusion : (f : Route S T) (g : Route T U)
         (a : A → B) (b : B → C) (c : A → C)
         (R : C → C → Set l) → (∀ x → R (b (a x)) (c x)) →
         (xs : Tree S A) → Rel R (project g b (project f a xs)) (project (compose f g) c xs)
fusion f g a b c R h (done x) = result (h x)
fusion f g a b c R h (ask q k) = step (send g (send f q)) λ r →
  let u = replies f q
      v = replies g (send f q)
      x = cast u (cast v r)
  in subst (λ y → Rel R (project g b (project f a (k x))) (project (compose f g) c (k y)))
           (cast-compose v u r) (fusion f g a b c R h (k x))

data Pairs {i j} {A : Set i} (R : A → A → Set j) : List A → List A → Set (i ⊔ j) where
  nil : Pairs R [] []
  cons : ∀ {x y xs ys} → R x y → Pairs R xs ys → Pairs R (x ∷ xs) (y ∷ ys)

map-pairs : (a : A → B) (b : B → C) (c : A → C)
            (R : C → C → Set l) → (∀ x → R (b (a x)) (c x)) →
            (xs : List A) → Pairs R (map b (map a xs)) (map c xs)
map-pairs a b c R h [] = nil
map-pairs a b c R h (x ∷ xs) = cons (h x) (map-pairs a b c R h xs)

-- Tags, grouping and field names are static. A sum carries its chosen
-- tag and hence its dependent payload type. A product/implicit binder
-- can be selected without invoking any of the computation arrows.
module Layers (i : Level) (Layer : Set) where
  data Shape : Set (lsuc i) where
    plain : Set i → Shape
    fields : (I : Set i) → (I → Shape) → Shape
    branch : (I : Set i) → (I → Shape) → Shape
    many : Shape → Shape
    call : (I : Set i) → (I → Layer) → (I → Shape) → Shape

  Value : Shape → Signature → Set i
  Value (plain A) S = A
  Value (fields I F) S = (x : I) → Value (F x) S
  Value (branch I F) S = Σ I (λ x → Value (F x) S)
  Value (many D) S = List (Value D S)
  Value (call I key F) S = (x : I) → Tree S (Value (F x) S)

  Same : (D : Shape) (S : Signature) → Value D S → Value D S → Set i
  Same (plain _) S = _≡_
  Same (fields I F) S = λ a b → ∀ x → Same (F x) S (a x) (b x)
  Same (branch I F) S = λ a b →
    Σ (fst a ≡ fst b) λ e → Same (F (fst b)) S (subst (λ x → Value (F x) S) e (snd a)) (snd b)
  Same (many D) S = Pairs (Same D S)
  Same (call I key F) S = λ a b → ∀ x → Rel (Same (F x) S) (a x) (b x)

  adapt : (r : Layer → Route S T) (D : Shape) → Value D S → Value D T
  adapt r (plain _) x = x
  adapt r (fields I F) a = λ x → adapt r (F x) (a x)
  adapt r (branch I F) (x , a) = x , adapt r (F x) a
  adapt r (many D) xs = map (adapt r D) xs
  adapt r (call I key F) a = λ x → project (r (key x)) (adapt r (F x)) (a x)

  inline : (f : Layer → Route S T) (g : Layer → Route T U)
           (D : Shape) (x : Value D S) →
           Same D U (adapt g D (adapt f D x)) (adapt (λ l → compose (f l) (g l)) D x)
  inline f g (plain _) x = refl
  inline f g (fields I F) a x = inline f g (F x) (a x)
  inline f g (branch I F) (x , a) = refl , inline f g (F x) a
  inline {U = U} f g (many D) xs =
    map-pairs (adapt f D) (adapt g D) (adapt (λ l → compose (f l) (g l)) D)
              (Same D U) (inline f g D) xs
  inline {U = U} f g (call I key F) a x =
    fusion (f (key x)) (g (key x)) (adapt f (F x)) (adapt g (F x))
           (adapt (λ l → compose (f l) (g l)) (F x)) (Same (F x) U)
           (inline f g (F x)) (a x)

  module Routing (S : Signature) (Slot : Set) where
    open Activation.Activate S Slot hiding (inline)

    -- Stage one fixes the source in the lexical type of each layer.
    -- Only stage two receives a family of actual activations.
    store : (Layer → Command S → Source) → (D : Shape) → Value D S → Value D (mark Source)
    store origins = adapt (tag ∘ origins)

    supply : (Layer → Env) → (D : Shape) → Value D (mark Source) → Value D (mark ℕ)
    supply at = adapt (route-at ∘ at)

    specialize : (origins : Layer → Command S → Source) (at : Layer → Env)
                 (D : Shape) (x : Value D S) →
                 Same D (mark ℕ) (supply at D (store origins D x))
                   (adapt (λ l → compose (tag (origins l)) (route-at (at l))) D x)
    specialize origins at = inline (tag ∘ origins) (route-at ∘ at)


    -- All requests in this view originate in abstract parameters. Any
    -- family of newly installed local handlers leaves the entire view
    -- related to the same caller-only implementation. No restriction on
    -- the reply type or equality of the functional fields is needed.
    bypass : (origins : Layer → Command S → Slot) (at : Layer → Env)
             (local : Layer → Command S → ℕ) (D : Shape) (x : Value D S) →
             Same D (mark ℕ)
               (supply (λ l → install (at l) (local l)) D
                 (store (λ l q → parameter (origins l q)) D x))
               (adapt (λ l → route (λ q → Env.caller (at l) (origins l q) q , q)
                                   (λ q → refl)) D x)
    bypass origins at local =
      specialize (λ l q → parameter (origins l q)) (λ l → install (at l) (local l))
