{-# OPTIONS --safe --without-K #-}

module Core where

open import Agda.Primitive using (Setω; _⊔_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List public using (List; []; _∷_)

-- Keep the two nominal Id families distinct even in the same client.
data Stage : Set where
  first second : Stage

module Identity (stage : Stage) where
  data Id {u} (A : Set u) (a : A) : A → Set u where
    refl : Id A a a

  id-refl : ∀ {u} {A : Set u} (a : A) → Id A a a
  id-refl a = refl

  inductor : ∀ {u v} {A : Set u} {a b : A}
    (C : {x : A} → Id A a x → Set v) →
    C refl → (p : Id A a b) → C p
  inductor C d refl = d

  Funext : Setω
  Funext = ∀ {u v} {A : Set u} {B : A → Set v} {f g : (x : A) → B x} →
    ((x : A) → Id (B x) (f x) (g x)) → Id ((x : A) → B x) f g

-- Assumptions on the second-stage model. The two computation witnesses
-- are paths. Neither operation reduces definitionally at a constant path.
record Paths : Setω where
  field
    Path : ∀ {u} (A : Set u) → A → A → Set u
    constant : ∀ {u} {A : Set u} (a : A) → Path A a a
    map-line : ∀ {u v} {A : Set u} {B : Set v} {a b : A}
      (f : A → B) → Path A a b → Path B (f a) (f b)
    abstract-line : ∀ {u v} {A : Set u} {B : A → Set v} {f g : (x : A) → B x} →
      ((x : A) → Path (B x) (f x) (g x)) → Path ((x : A) → B x) f g
    move : ∀ {u v} {A : Set u} {a b : A} (F : A → Set v) → Path A a b → F a → F b
    move-refl : ∀ {u v} {A : Set u} {a : A} (F : A → Set v) (z : F a) →
      Path (F a) (move F (constant a) z) z
    induct : ∀ {u v} {A : Set u} {a b : A} (C : {x : A} → Path A a x → Set v) →
      C (constant a) → (p : Path A a b) → C p
    induct-refl : ∀ {u v} {A : Set u} {a : A} (C : {x : A} → Path A a x → Set v)
      (d : C (constant a)) → Path (C (constant a)) (induct C d (constant a)) d

data Empty : Set where

empty-inductor : ∀ {v} (C : Empty → Set v) (e : Empty) → C e
empty-inductor C ()

data W {u v} (A : Set u) (B : A → Set v) : Set (u ⊔ v) where
  sup : (a : A) → (B a → W A B) → W A B

tree-inductor : ∀ {u v w} {A : Set u} {B : A → Set v}
  (C : W A B → Set w) →
  ((a : A) (f : B a → W A B) → ((i : B a) → C (f i)) → C (sup a f)) →
  (t : W A B) → C t
tree-inductor C step (sup a f) = step a f (λ i → tree-inductor C step (f i))

tree-at-sup : ∀ {u v w} {A : Set u} {B : A → Set v}
  (C : W A B → Set w)
  (step : (a : A) (f : B a → W A B) → ((i : B a) → C (f i)) → C (sup a f))
  (a : A) (f : B a → W A B) →
  tree-inductor C step (sup a f) ≡ step a f (λ i → tree-inductor C step (f i))
tree-at-sup C step a f = refl

list-inductor : ∀ {u v} {A : Set u} (C : List A → Set v) →
  C [] → ((x : A) (xs : List A) → C xs → C (x ∷ xs)) → (xs : List A) → C xs
list-inductor C z s [] = z
list-inductor C z s (x ∷ xs) = s x xs (list-inductor C z s xs)
