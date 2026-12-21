{-# OPTIONS --safe --cubical=no-glue #-}

module Cubical.Identity where

open import Agda.Primitive public using (Level; lzero; lsuc; _⊔_)
open import Agda.Primitive.Cubical public
  using (I; i0; i1; PathP; Partial; primTransp; primHComp; primComp; primPOr)
  renaming (primIMin to _∧_; primIMax to _∨_; primINeg to ~_)
open import Agda.Builtin.Equality public renaming (_≡_ to Id)
open import Agda.Builtin.Cubical.Path public using () renaming (_≡_ to Path)

private
  variable
    i j k : Level
    A : Set i
    B : Set j
    a b c : A

-- Inductive equality has a variable endpoint in its eliminator.
id-induction : (C : (x : A) → Id a x → Set j) →
               C a refl → (p : Id a b) → C b p
id-induction C base refl = base

id-β : (C : (x : A) → Id a x → Set j) (d : C a refl) →
       Id (id-induction C d refl) d
id-β C d = refl

-- A dimension substitution need not be injective. In particular it may
-- identify two dimensions or specialize them to either endpoint.
id-β-in-dimension : (X : I → Set i) (x : (r : I) → X r)
                     (C : (r : I) (y : X r) → Id (x r) y → Set j)
                     (d : (r : I) → C r (x r) refl) (σ : I → I) (r : I) →
                     Id (id-induction (C (σ r)) (d (σ r)) refl) (d (σ r))
id-β-in-dimension X x C d σ r = refl

transport : (F : A → Set j) → Id a b → F a → F b
transport F p v = id-induction (λ x _ → F x) v p

transport-β : (F : A → Set j) (v : F a) → Id (transport F refl v) v
transport-β F v = refl

constant : (x : A) → Path x x
constant x _ = x

left : (p : Path a b) → Id (p i0) a
left p = refl

right : (p : Path a b) → Id (p i1) b
right p = refl

map : (f : A → B) → Path a b → Path (f a) (f b)
map f p r = f (p r)

-- This is transport along an entire path. Its reflexivity law is a
-- path supplied by varying the extent, not a judgmental rewrite.
path-transport : (F : A → Set j) → Path a b → F a → F b
path-transport F p v = primTransp (λ r → F (p r)) i0 v

path-transport-refl : (F : A → Set j) (v : F a) →
                      Path (path-transport F (constant a) v) v
path-transport-refl {a = a} F v r = primTransp (λ _ → F a) r v

-- The interval connection is in the model. It never appears in the
-- Spore grammar of structural coordinates.
path-induction : (C : (x : A) → Path a x → Set j) →
                 C a (constant a) → (p : Path a b) → C b p
path-induction C d p = primTransp (λ r → C (p r) (λ s → p (r ∧ s))) i0 d

path-induction-refl : (C : (x : A) → Path a x → Set j) (d : C a (constant a)) →
                      Path (path-induction C d (constant a)) d
path-induction-refl {a = a} C d = path-transport-refl {a = a} (λ _ → C a (constant a)) d

module Functions {i j} {A : Set i} {B : A → Set j} {f g : (a : A) → B a} where
  id-pointwise : Id f g → (a : A) → Id (f a) (g a)
  id-pointwise p a = transport (λ h → Id (f a) (h a)) p refl

  function-path : ((a : A) → Path (f a) (g a)) → Path f g
  function-path h r a = h a r

  pointwise : Path f g → (a : A) → Path (f a) (g a)
  pointwise p a r = p r a

  pointwise-function : (h : (a : A) → Path (f a) (g a)) → Id (pointwise (function-path h)) h
  pointwise-function h = refl

  function-pointwise : (p : Path f g) → Id (function-path (pointwise p)) p
  function-pointwise p = refl

  endpoints₀ : (h : (a : A) → Path (f a) (g a)) → Id (function-path h i0) f
  endpoints₀ h = refl

  endpoints₁ : (h : (a : A) → Path (f a) (g a)) → Id (function-path h i1) g
  endpoints₁ h = refl

id-pointwise-refl : {B : A → Set j} (f : (x : A) → B x) (x : A) →
                    Id (Functions.id-pointwise {B = B} {f = f} refl x) refl
id-pointwise-refl f x = refl
