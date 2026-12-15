{-# OPTIONS --safe --cubical=no-glue #-}

module Cubical.Views where

open import Cubical.Identity
open import Cubical.Kernel using (module Bridge)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

private
  variable
    i j k : Level
    A : Set i
    B : Set j
    C : Set k
    x y z : A

-- Applying a checked view to a path is pointwise. This also covers
-- hidden projections and functions stored as fields.
composition : (f : A → B) (g : B → C) (p : Path x y) →
              Id (map g (map f p)) (map (λ a → g (f a)) p)
composition f g p = refl

congr-arg : (f : A → B) → Id x y → Id (f x) (f y)
congr-arg f refl = refl

compose-id : (f : A → B) (g : B → C) (p : Id x y) →
             Id (congr-arg g (congr-arg f p)) (congr-arg (λ a → g (f a)) p)
compose-id f g refl = refl

at-argument : {F : A → Set j} {f g : (a : A) → F a} →
              Id f g → (a : A) → Id (f a) (g a)
at-argument refl a = refl

reverse : Path x y → Path y x
reverse p r = p (~ r)

concat : Path x y → Path y z → Path x z
concat {x = x} p q r = primHComp (λ s → λ where
  (r = i0) → x
  (r = i1) → q s) (p r)

module Dependent {i j} {A : Set i} (F : A → Set j) {x : A} (u : F x) where
  align-id : ∀ {y} (p : Id x y) {v : F y} → Id (transport F p u) v →
             Id {A = Σ A F} (x , u) (y , v)
  align-id refl refl = refl

  -- The vertical path must be composed with the reflexivity witness.
  -- At no point do we identify a general transport with its input.
  dependent-path : ∀ {y} (p : Path x y) (v : F y) → Path (path-transport F p u) v →
                   PathP (λ r → F (p r)) u v
  dependent-path p = path-induction
    (λ y q → (v : F y) → Path (path-transport F q u) v → PathP (λ r → F (q r)) u v)
    (λ v h → concat (reverse (path-transport-refl F u)) h) p

  align-path : ∀ {y} (p : Path x y) {v : F y} → Path (path-transport F p u) v →
               Path {A = Σ A F} (x , u) (y , v)
  align-path p {v} h r = p r , dependent-path p v h r

  fields : ∀ {y} {v : F y} → Path {A = Σ A F} (x , u) (y , v) →
           Σ (Path x y) λ p → PathP (λ r → F (p r)) u v
  fields p = (λ r → fst (p r)) , (λ r → snd (p r))

-- A self-returning method is interpreted as a function over an already
-- constructed value. A proof is never obtained by comparing captures.
module Recursive {i j} (Label : Set i) (Key : Set j) where
  data Object : Set (i ⊔ j) where
    leaf : Label → Object
    branch : Label → (Key → Object) → Object

  self : Object → Object
  self o = o

  data Equal : Object → Object → Set (i ⊔ j) where
    same-leaf : ∀ {a b} → Id a b → Equal (leaf a) (leaf b)
    same-branch : ∀ {a b f g} → Id a b → ((k : Key) → Equal (f k) (g k)) →
                  Equal (branch a f) (branch b g)

  sound : ∀ {x y} → Equal x y → Id x y
  sound (same-leaf refl) = refl
  sound (same-branch {a} {.a} {f} {g} refl h) =
    congr-arg (branch a) (Bridge.funext {B = λ _ → Object} {f} {g} (λ k → sound (h k)))

  self-congruent : ∀ {x y} → Equal x y → Id (self x) (self y)
  self-congruent h = congr-arg self (sound h)
