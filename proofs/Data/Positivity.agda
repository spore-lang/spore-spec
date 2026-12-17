{-# OPTIONS --safe --without-K #-}

open import Foundation

-- I names all indices of all families in the recursive group. Occurrences
-- outside the group have already been interpreted as constants. In a
-- function domain the permission to mention the group is lost permanently.
module Data.Positivity (I : Set) where

open import Arithmetic.Primitive using (When)
open import PathRules using (Rules; module Derived)
open import Data.Induction using (Description; describe; μ; node; module Eliminate)

data Code : Set₁ where
  fixed : Set → Code
  rec : I → Code
  product sum arr : Code → Code → Code
  nest : (A : Set) → (A → Set) → Code → Code

Family = I → Set

meaning : Code → Family → Set
meaning (fixed A) X = A
meaning (rec i) X = X i
meaning (product P Q) X = meaning P X × meaning Q X
meaning (sum P Q) X = meaning P X ⊎ meaning Q X
meaning (arr P Q) X = meaning P X → meaning Q X
meaning (nest A B P) X = Σ A (λ a → B a → meaning P X)

-- Strict differs from positivity by variance. In particular even two
-- reversals do not turn a recursive function input into a child.
Strict : Bool → Code → Set
Strict b (fixed A) = ⊤
Strict b (rec i) = When b
Strict b (product P Q) = Strict b P × Strict b Q
Strict b (sum P Q) = Strict b P × Strict b Q
Strict b (arr P Q) = Strict false P × Strict b Q
Strict b (nest A B P) = Strict b P

both : ∀ {A B : Set} → Dec A → Dec B → Dec (A × B)
both (no n) _ = no (n ∘ fst)
both _ (no n) = no (n ∘ snd)
both (yes a) (yes b) = yes (a , b)

decide : (b : Bool) (P : Code) → Dec (Strict b P)
decide b (fixed _) = yes tt
decide true (rec _) = yes tt
decide false (rec _) = no (λ ())
decide b (product P Q) = both (decide b P) (decide b Q)
decide b (sum P Q) = both (decide b P) (decide b Q)
decide b (arr P Q) = both (decide false P) (decide b Q)
decide b (nest A B P) = decide b P

double-negative : ∀ i → ¬ Strict true (arr (arr (rec i) (fixed ⊥)) (fixed ⊥))
double-negative i ((() , _) , _)

-- The position of an argument to a mutable cell must be independent of
-- the recursive group. Use the read and write signatures to expose both
-- polarities. This is a variance test, not a pure implementation of Ref.
cell : Code → Code
cell A = product (arr (fixed ⊤) A) (arr A (fixed ⊤))

cell-independent : (A : Code) → Strict true (cell A) → Strict false A
cell-independent A (_ , (closed , _)) = closed

no-recursive-cell : (i : I) → ¬ Strict true (cell (rec i))
no-recursive-cell i = cell-independent (rec i)

-- An accepted input type is invariant under arbitrary replacement
-- of the entire group. No decidable equality of types is required.
constant : (P : Code) → Strict false P → (X Y : Family) → meaning P X ≡ meaning P Y
constant (fixed _) _ X Y = refl
constant (rec _) () X Y
constant (product P Q) (p , q) X Y = cong₂ _×_ (constant P p X Y) (constant Q q X Y)
constant (sum P Q) (p , q) X Y = cong₂ _⊎_ (constant P p X Y) (constant Q q X Y)
constant (arr P Q) (p , q) X Y =
  cong₂ (λ A B → A → B) (constant P p X Y) (constant Q q X Y)
constant (nest A B P) p X Y = cong (λ T → Σ A (λ a → B a → T)) (constant P p X Y)

-- The compiler splits a layer into non-recursive data and a function
-- supplying its strictly smaller children. A position determines *which*
-- family/index is requested, including for mutual and nested data.
record Layer : Set₁ where
  constructor layer
  field
    Shape : Set
    Pos : Shape → Set
    next : (a : Shape) → Pos a → I

  Payload : Family → Set
  Payload X = Σ Shape (λ a → (b : Pos a) → X (next a b))
open Layer

prod : Layer → Layer → Layer
prod L M = layer (Shape L × Shape M)
  (λ { (a , b) → Pos L a ⊎ Pos M b })
  (λ where (a , b) (inl x) → next L a x
           (a , b) (inr y) → next M b y)

choice : Layer → Layer → Layer
choice L M = layer (Shape L ⊎ Shape M)
  (λ where (inl a) → Pos L a
           (inr b) → Pos M b)
  (λ where (inl a) → next L a
           (inr b) → next M b)

power : Set → Layer → Layer
power A L = layer (A → Shape L)
  (λ f → Σ A (λ a → Pos L (f a)))
  (λ f (a , p) → next L (f a) p)

nested : (A : Set) → (A → Set) → Layer → Layer
nested A B L = layer (Σ A (λ a → Shape (power (B a) L)))
  (λ { (a , f) → Pos (power (B a) L) f })
  (λ { (a , f) → next (power (B a) L) f })

Domain : Code → Set
Domain P = meaning P (λ _ → ⊥)

compile : (P : Code) → Strict true P → Layer
compile (fixed A) _ = layer A (λ _ → ⊥) (λ _ ())
compile (rec i) _ = layer ⊤ (λ _ → ⊤) (λ _ _ → i)
compile (product P Q) (p , q) = prod (compile P p) (compile Q q)
compile (sum P Q) (p , q) = choice (compile P p) (compile Q q)
compile (arr P Q) (p , q) = power (Domain P) (compile Q q)
compile (nest A B P) p = nested A B (compile P p)

module Encode (X : Family) where
  put : (P : Code) (p : Strict true P) → meaning P X → Payload (compile P p) X
  put (fixed _) _ a = a , λ ()
  put (rec i) _ x = tt , λ _ → x
  put (product P Q) (p , q) (a , b) with put P p a | put Q q b
  ... | (s , f) | (t , g) = (s , t) , λ where
    (inl x) → f x
    (inr y) → g y
  put (sum P Q) (p , q) (inl a) = inl (fst (put P p a)) , snd (put P p a)
  put (sum P Q) (p , q) (inr b) = inr (fst (put Q q b)) , snd (put Q q b)
  put (arr P Q) (p , q) f =
    (λ a → fst (go a)) , λ { (a , k) → snd (go a) k }
    where
      go = λ a → put Q q (f (cast (constant P p (λ _ → ⊥) X) a))
  put (nest A B P) p (a , f) =
    (a , (λ b → fst (put P p (f b)))) , λ { (b , k) → snd (put P p (f b)) k }

  get : (P : Code) (p : Strict true P) → Payload (compile P p) X → meaning P X
  get (fixed _) _ (a , _) = a
  get (rec i) _ (tt , f) = f tt
  get (product P Q) (p , q) ((s , t) , f) =
    get P p (s , λ k → f (inl k)) , get Q q (t , λ k → f (inr k))
  get (sum P Q) (p , q) (inl s , f) = inl (get P p (s , f))
  get (sum P Q) (p , q) (inr t , f) = inr (get Q q (t , f))
  get (arr P Q) (p , q) (s , f) x =
    let a = cast (sym (constant P p (λ _ → ⊥) X)) x
    in get Q q (s a , λ k → f (a , k))
  get (nest A B P) p ((a , s) , f) = a , λ b → get P p (s b , λ k → f (b , k))

  undo : ∀ {A B : Set} (e : A ≡ B) (b : B) → cast e (cast (sym e) b) ≡ b
  undo refl b = refl

  module Law (R : Rules) where
    open Derived R using (funext)

    preserve : (P : Code) (p : Strict true P) (a : meaning P X) →
               get P p (put P p a) ≡ a
    preserve (fixed _) _ a = refl
    preserve (rec _) _ a = refl
    preserve (product P Q) (p , q) (a , b) = cong₂ _,_ (preserve P p a) (preserve Q q b)
    preserve (sum P Q) (p , q) (inl a) = cong inl (preserve P p a)
    preserve (sum P Q) (p , q) (inr b) = cong inr (preserve Q q b)
    preserve (arr P Q) (p , q) f = funext λ x →
      let e = constant P p (λ _ → ⊥) X
      in trans (preserve Q q (f (cast e (cast (sym e) x)))) (cong f (undo e x))
    preserve (nest A B P) p (a , f) = cong (a ,_) (funext λ b → preserve P p (f b))

module Group (codes : I → Code) (proof : (i : I) → Strict true (codes i)) where
  L : I → Layer
  L i = compile (codes i) (proof i)

  D : Description I lzero lzero
  D = describe (λ i → Shape (L i)) (λ {i} → Pos (L i)) (λ {i} → next (L i))

  Data : Family
  Data = μ D

  intro : (i : I) → meaning (codes i) Data → Data i
  intro i x = node (fst (put x)) (snd (put x))
    where
      put = Encode.put Data (codes i) (proof i)

  project : (i : I) → Data i → meaning (codes i) Data
  project i (node a f) = Encode.get Data (codes i) (proof i) (a , f)

  β : (R : Rules) (i : I) (x : meaning (codes i) Data) → project i (intro i x) ≡ x
  β R i = Encode.Law.preserve Data R (codes i) (proof i)

-- A negative record would allow the self-application that makes the
-- empty type inhabited. No computation rule for the projection is needed.
no-negative-record : ∀ {i} {Bad : Set i} → ((Bad → ⊥) → Bad) → (Bad → Bad → ⊥) → ⊥
no-negative-record wrap run = let apply = λ x → run x x in apply (wrap apply)
