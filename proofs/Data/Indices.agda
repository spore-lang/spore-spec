{-# OPTIONS --safe --without-K #-}

module Data.Indices where

open import Foundation
open import Effects.Tree using (Signature; Tree; save; _≈_; ask; done; step; same)

-- A lexical constructor owns a telescope D c. Only index c d is exposed
-- as the index of the family. In particular, index need not be injective.
module Family {i t d f} (I : Set i) (Tag : Set t) (D : Tag → Set d)
              (Fields : (c : Tag) → D c → Set f)
              (index : (c : Tag) → D c → I) where

  data Value : I → Set (i ⊔ t ⊔ d ⊔ f) where
    pack : (c : Tag) (a : D c) → Fields c a → Value (index c a)

  -- When a neutral subject is opened the branch has both a fresh
  -- parameter and an equation. Pattern matching does not cast every
  -- inhabitant of the family to some chosen instance of the parameter.
  Branch : Tag → I → Set (i ⊔ d ⊔ f)
  Branch c j = Σ (D c) λ a → (index c a ≡ j) × Fields c a

  View : I → Set (i ⊔ t ⊔ d ⊔ f)
  View j = Σ Tag λ c → Branch c j

  expose : ∀ {j} → Value j → View j
  expose (pack c a fs) = c , a , refl , fs

  close : ∀ {j} → View j → Value j
  close (c , a , e , fs) = subst Value e (pack c a fs)

  η : ∀ {j} (x : Value j) → close (expose x) ≡ x
  η (pack c a fs) = refl

  -- The equation's right endpoint varies here. No contraction of
  -- arbitrary loops at a fixed index is used.
  β : ∀ {j} (x : View j) → expose (close x) ≡ x
  β (c , a , refl , fs) = refl

  reindex : ∀ {j k} (e : j ≡ k) (x : Value j) →
            expose (subst Value e x) ≡ subst View e (expose x)
  reindex refl x = refl

  apart : ∀ {j c} → ((a : D c) → ¬ (index c a ≡ j)) → ¬ Branch c j
  apart neq (a , e , _) = neq a e

  empty : ∀ {j} → ((c : Tag) → ¬ Branch c j) → ¬ Value j
  empty none (pack c a fs) = none c (a , refl , fs)

  module Match {r} (C : (j : I) → Value j → Set r) where
    Arms : Set (t ⊔ d ⊔ f ⊔ r)
    Arms = (c : Tag) (a : D c) (fs : Fields c a) → C (index c a) (pack c a fs)

    direct : Arms → (j : I) (x : Value j) → C j x
    direct arm .(index c a) (pack c a fs) = arm c a fs

    branch : Arms → (j : I) (u : View j) → C j (close u)
    branch arm .(index c a) (c , a , refl , fs) = arm c a fs

    expanded : Arms → (j : I) (x : Value j) → C j x
    expanded arm j x = subst (C j) (η x) (branch arm j (expose x))

    same-motive : (arm : Arms) (j : I) (x : Value j) → expanded arm j x ≡ direct arm j x
    same-motive arm .(index c a) (pack c a fs) = refl

  module Execute {r} (C : (j : I) → Value j → Set r) where
    -- Replacing the constructor match by its telescope expansion
    -- evaluates an effectful subject once, even at a dependent result.
    once : {S : Signature} (arm : Match.Arms (λ j x → Tree S (C j x)))
           (j : I) (source : Tree S (Value j)) →
           save {P = C j} source (Match.expanded (λ k x → Tree S (C k x)) arm j)
           ≈ save {P = C j} source (Match.direct (λ k x → Tree S (C k x)) arm j)
    once arm j (done (pack c a fs)) = same _
    once arm j (ask op k) = step op (λ reply → once arm j (k reply))

  -- Retaining the particular branch is compatible with an extension
  -- of its fields. No inverse from visible fields to a subtype is needed.
  module Extension {u} (c : Tag) (a : D c) (Extra : Set u) (base : Extra → Fields c a) where
    up : Extra → Value (index c a)
    up x = pack c a (base x)

    observed : ∀ {r} {R : Set r} (observe : Value (index c a) → R)
               {x y} → base x ≡ base y → observe (up x) ≡ observe (up y)
    observed observe eq = cong (observe ∘ pack c a) eq

-- A concrete dependent recursive branch. The field is at the predecessor
-- index, the result is at its successor. No branch exists at zero.
data Fin : ℕ → Set where
  first : (k : ℕ) → Fin (suc k)
  more : (k : ℕ) → Fin k → Fin (suc k)

absent : ¬ Fin 0
absent ()

induct : ∀ {i} (P : (n : ℕ) → Fin n → Set i) →
         ((k : ℕ) → P (suc k) (first k)) →
         ((k : ℕ) (x : Fin k) → P k x → P (suc k) (more k x)) →
         (n : ℕ) (x : Fin n) → P n x
induct P z s .(suc k) (first k) = z k
induct P z s .(suc k) (more k x) = s k x (induct P z s k x)

bound : ∀ {n} → Fin n → ℕ
bound {n} x = n

inside : ∀ {n} → Fin n → ℕ
inside (first k) = zero
inside (more k x) = bound x

previous : ∀ k (x : Fin k) → inside (more k x) ≡ k
previous k x = refl

-- A non-injective index cannot justify solving an existential by
-- inspecting the family head. Dropping a computationally observed
-- parameter would identify two programs with different results.
module Seal = Family ⊤ ⊤ (λ _ → ℕ) (λ _ _ → ⊤) (λ _ _ → tt)

read : Seal.Value tt → ℕ
read x = fst (snd (Seal.expose x))

forget : Seal.Value tt → ⊤
forget x = tt

no-recovery : ¬ Σ (⊤ → ℕ) (λ recover → (v : Seal.Value tt) → recover (forget v) ≡ read v)
no-recovery (recover , all) = absurd (trans (sym (all (Seal.pack tt 0 tt))) (all (Seal.pack tt 1 tt)))
  where
    absurd : 0 ≡ 1 → ⊥
    absurd ()
