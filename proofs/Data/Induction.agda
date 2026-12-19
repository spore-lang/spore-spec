{-# OPTIONS --safe --without-K #-}

module Data.Induction where

open import Foundation

private
  variable
    i j k : Level
    A : Set i
    B : A → Set j

list-elim : (C : List A → Set k) → C [] →
            ((x : A) (xs : List A) → C xs → C (x ∷ xs)) → (xs : List A) → C xs
list-elim C z s [] = z
list-elim C z s (x ∷ xs) = s x xs (list-elim C z s xs)

data W {i j} (A : Set i) (B : A → Set j) : Set (i ⊔ j) where
  sup : (a : A) → (B a → W A B) → W A B

Step : (A : Set i) (B : A → Set j) (C : W A B → Set k) → Set (i ⊔ j ⊔ k)
Step A B C = (a : A) (f : B a → W A B) → ((x : B a) → C (f x)) → C (sup a f)

w-elim : (C : W A B → Set k) → Step A B C → (w : W A B) → C w
w-elim C s (sup a f) = s a f λ x → w-elim C s (f x)

-- General strictly positive indexed signatures. Mutual recursion uses
-- a sum of indices. A nested signature composes shapes and positions.
-- Labels can include arbitrary NON-recursive fields and equality guards.
record Description {i} (I : Set i) (s p : Level) : Set (i ⊔ lsuc (s ⊔ p)) where
  constructor describe
  field
    Shape : I → Set s
    Position : ∀ {x} → Shape x → Set p
    next : ∀ {x} → (a : Shape x) → Position a → I
open Description public

private
  variable
    s p t r : Level
    I : Set i
    D : Description I s p

-- In particular there is no position whose own type mentions μ.
data μ {i s p} {I : Set i} (D : Description I s p) : I → Set (i ⊔ s ⊔ p) where
  node : ∀ {x} → (a : Shape D x) → ((b : Position D a) → μ D (next D a b)) → μ D x

module Eliminate {i s p k} {I : Set i} {D : Description I s p}
                 (C : (x : I) → μ D x → Set k)
                 (step : (x : I) (a : Shape D x) (f : (b : Position D a) → μ D (next D a b)) →
                         ((b : Position D a) → C (next D a b) (f b)) → C x (node a f)) where
  induction : (x : I) → (w : μ D x) → C x w
  induction x (node a f) = step x a f (λ b → induction (next D a b) (f b))

  β : (x : I) (a : Shape D x) (f : (b : Position D a) → μ D (next D a b)) →
      induction x (node a f) ≡ step x a f (λ b → induction (next D a b) (f b))
  β x a f = refl

-- Adding a disjoint family of branches preserves the injection and
-- introduces a new induction case. Membership comes from the tag.
extend : Description I s p → Description I t p → Description I (s ⊔ t) p
extend D E = describe (λ x → Shape D x ⊎ Shape E x)
  (λ where (inl a) → Position D a
           (inr b) → Position E b)
  (λ where (inl a) → next D a
           (inr b) → next E b)

-- The two layers compose before taking a fixed point. An outer node
-- specifies one inner shape for every position. Paths pick both indices.
nest : Description I s p → Description I t r → Description I (s ⊔ p ⊔ t) (p ⊔ r)
nest D E = describe
  (λ x → Σ (Shape D x) (λ a → (b : Position D a) → Shape E (next D a b)))
  (λ { (a , f) → Σ (Position D a) (λ b → Position E (f b)) })
  (λ { (a , f) (b , c) → next E (f b) c })

-- Reindexing an inductive family changes its available constructors.
-- An empty fibre is refuted by inspecting a node, never by treating an
-- unknown index as inconsistent.
empty : ∀ {x} → (Shape D x → ⊥) → μ D x → ⊥
empty impossible (node a f) = impossible a

module Vector (X : Set i) where
  data Tag : ℕ → Set i where
    nil : Tag 0
    cons : ∀ {n} → X → Tag (suc n)

  positions : ∀ {n} → Tag n → Set
  positions nil = ⊥
  positions (cons x) = ⊤

  previous : ∀ {n} → (a : Tag n) → positions a → ℕ
  previous nil ()
  previous {suc n} (cons x) tt = n

  V : Description ℕ i lzero
  V = describe Tag positions previous

  Vec : ℕ → Set i
  Vec = μ V

  private
    First : ℕ → Set i
    First zero = X → X
    First (suc _) = X

    first : ∀ {n} → Vec n → First n
    first (node nil f) = id
    first (node (cons x) f) = x

  head : ∀ {n} → Vec (suc n) → X
  head = first

  forget : (n : ℕ) → Vec n → List X
  forget = Eliminate.induction {D = V} (λ _ _ → List X)
    λ where .zero nil _ _ → []
            .(suc _) (cons x) f ih → x ∷ ih tt

  exact-length : (n : ℕ) → (xs : Vec n) → length (forget n xs) ≡ n
  exact-length = Eliminate.induction {D = V} (λ n v → length (forget n v) ≡ n)
    λ where .zero nil _ _ → refl
            .(suc _) (cons x) f ih → cong suc (ih tt)
