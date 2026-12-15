{-# OPTIONS --safe --without-K #-}

module Views.Recursive where

open import Foundation
open import Data.Induction using (W; sup)
open import Data.WellFounded using (Acc; WF; below; no-chain)
open import PathRules using (Rules; module Derived)
open import Views.Specialization using (Schema; Value; Route; origin; up; Equal; assemble; reflexive)

-- A label is the complete telescope at the current node. A method can
-- return the receiver and can call any method on a recursive field.
-- The fields, including any function slots, do not store the method table.
record Container : Set₁ where
  constructor container
  field
    shape : Schema
    key : Value shape → Set
open Container

Object : Container → Set
Object X = W (Value (shape X)) (key X)

private
  variable
    X Y Z : Container

record Map (X Y : Container) : Set where
  constructor change
  field
    label : Value (shape X) → Value (shape Y)
    index : (s : Value (shape X)) → key Y (label s) → key X s
open Map

-- Lifting a verified record plan: the recursive payload is covariant,
-- so a query into the target must be translated in the reverse direction.
plan : ∀ {P} (r : Route P) (D : Value (origin r) → Set) (E : Value P → Set) →
       ((s : Value (origin r)) → E (up r s) → D s) →
       Map (container (origin r) D) (container P E)
plan r D E = change (up r)

apply : Map X Y → Object X → Object Y
apply m (sup s f) = sup (label m s) (λ i → apply m (f (index m s i)))

identity : Map X X
identity = change id (λ s → id)

compose : Map X Y → Map Y Z → Map X Z
compose f g = change (label g ∘ label f) (λ s → index f s ∘ index g (label f s))

module Laws (R : Rules) where
  open Derived R using (funext)

  -- Structural recursion gives propositional composition and identity.
  -- Neither equation is made a conversion rule for a neutral receiver.
  composite : (f : Map X Y) (g : Map Y Z) (x : Object X) →
              apply g (apply f x) ≡ apply (compose f g) x
  composite f g (sup a k) =
    cong (sup (label g (label f a)))
         (funext λ i → composite f g (k (index f a (index g (label f a) i))))

  unchanged : (x : Object X) → apply (identity {X}) x ≡ x
  unchanged {X} (sup a k) =
    cong (sup a) (funext λ i → unchanged {X} (k i))

module Methods (X : Container) where
  Obj = Object X
  tag : Obj → Value (shape X)
  tag (sup a _) = a

  child : (x : Obj) → key X (tag x) → Obj
  child (sup _ k) i = k i

  -- A later label can have a different key type. Its branches are
  -- compared only after transport along the supplied label proof.
  data Same : Obj → Obj → Set where
    node : ∀ {a b f g} (e : Equal (shape X) a b) →
           ((i : key X a) → Same (f i) (g (subst (key X) (assemble (shape X) e) i))) →
           Same (sup a f) (sup b g)

  module Observe (R : Rules) where
    open Derived R using (funext)

    rebuild : ∀ {a b} {f : key X a → Obj} {g : key X b → Obj} (e : a ≡ b) →
              ((i : key X a) → f i ≡ g (subst (key X) e i)) →
              _≡_ {A = Obj} (sup a f) (sup b g)
    rebuild {a} refl h = cong (sup a) (funext h)

    sound : ∀ {x y} → Same x y → x ≡ y
    sound (node e h) = rebuild (assemble (shape X) e) λ i → sound (h i)

  data Child : Obj → Obj → Set where
    field-step : (x : Obj) (i : key X (tag x)) → Child (child x i) x

  descent : WF Child
  descent (sup a k) = below λ { _ (field-step .(sup a k) i) → descent (k i) }

  -- Several methods may refer to one another. The query is allowed to
  -- change arbitrarily between recursive calls. Only the receiver shrinks.
  module Table (Q : Set) (Result : Q → Obj → Set) where
    Bodies : Set
    Bodies = (x : Obj) → ((i : key X (tag x)) → (q : Q) → Result q (child x i)) →
             (q : Q) → Result q x

    invoke : Bodies → (x : Obj) → (q : Q) → Result q x
    invoke table (sup a k) = table (sup a k) (λ i → invoke table (k i))

    lookup : (b : Bodies) (x : Obj) (q : Q) →
             invoke b x q ≡ b x (λ i → invoke b (child x i)) q
    lookup b (sup a k) q = refl

    receiver-path : (b : Bodies) (q : Q) {x y : Obj} (e : x ≡ y) →
                    subst (Result q) e (invoke b x q) ≡ invoke b y q
    receiver-path b q refl = refl

    indirect-loop : (xs : ℕ → Q × Obj) →
                    (∀ n → Child (snd (xs (suc n))) (snd (xs n))) → ⊥
    indirect-loop xs = no-chain (snd ∘ xs) (descent (snd (xs 0)))

  module Return = Table ⊤ (λ _ _ → Obj)

  returns-self : (x : Obj) → Return.invoke (λ y _ _ → y) x tt ≡ x
  returns-self (sup a k) = refl

-- Selecting a child through an ancestor view still selects an actual
-- strict child. Projecting the receiver by itself is not a descent step.
tag-law : (m : Map X Y) (x : Object X) → label m (Methods.tag X x) ≡ Methods.tag Y (apply m x)
tag-law m (sup a k) = refl

project-child : (m : Map X Y) (x : Object X) (i : key Y (label m (Methods.tag X x))) →
                Σ (Object X) λ y → Methods.Child X y x ×
                  (apply m y ≡ Methods.child Y (apply m x)
                     (subst (key Y) (tag-law m x) i))
project-child m (sup a k) i = k (index m a i) , Methods.field-step (sup a k) (index m a i) , refl
