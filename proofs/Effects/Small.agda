{-# OPTIONS --safe --without-K #-}

module Effects.Small where

open import Foundation
open import Effects.Tree
open import Effects.Rows using (Route; widen)

-- All request inputs occur in the logical telescope, irrespective of
-- erasure. A dependent reply can inspect earlier entries. Quantification
-- over ordinary types at an operation site would require Set₁ here.
data Use : Set where erased retained : Use

data Inputs : Set₁ where
  ε : Inputs
  bind : Use → (X : Set) → (X → Inputs) → Inputs

values : Inputs → Set
values ε = ⊤
values (bind _ X rest) = Σ X λ x → values (rest x)

operation : (xs : Inputs) → (values xs → Set) → Signature
operation xs R = signature (values xs) R

erasure-preserves-level : (X : Set) (xs : X → Inputs) →
                          values (bind erased X xs) ≡ values (bind retained X xs)
erasure-preserves-level X xs = refl

-- S ranges over the static sort. Instantiation substitutes a signature,
-- not a term of an object-language universe.
nested : Signature → Set
nested S = Arrow S (Arrow S ℕ (λ _ → Bool)) (λ _ → ℕ)

-- A declaration may depend on an arbitrarily large formation parameter.
-- Its index stays outside the request telescope.
module Family {i : Level} (Index : Set i) (xs : Index → Inputs)
              (ReplyAt : (x : Index) → values (xs x) → Set) where

  at : Index → Signature
  at x = operation (xs x) (ReplyAt x)

  instantiate : ∀ {j} {Y : Set j} (σ : Y → Index) (y : Y) →
                (q : values (xs (σ y))) → Tree (at (σ y)) (ReplyAt (σ y) q)
  instantiate σ y q = request (at (σ y)) q

  specialize : ∀ {j k} {Y : Set j} {Z : Set k}
               (σ : Y → Index) (τ : Z → Y) (z : Z) (q : values (xs (σ (τ z)))) →
               instantiate (σ ∘ τ) z q ≡ instantiate σ (τ z) q
  specialize σ τ z q = refl

-- Generalization is a meta-level product. Reindexing does not change
-- the universe of the instantiated arrow or move its payload.
generalize : ∀ {i j} (S : Signature) {A : Set i} {P : A → Set j} →
             Arrow S A P → (T : Signature) → Route S T → Arrow T A P
generalize S f T r a = widen r (f a)

-- Diagonal obstruction to packing arbitrary higher values into a small
-- carrier, even if a representation tries to use callbacks or hidden
-- formation indices. A retraction for *all* large types would in particular
-- represent L → Set i, whose diagonal below has no representative.
module NoResizing {i : Level} (L : Set i) where
  Higher : Set (lsuc i)
  Higher = L → Set i

  diagonal : (decode : L → Higher) →
             ¬ ((P : Higher) → Σ L λ x → (y : L) → decode x y ≡ P y)
  diagonal decode onto with onto (λ x → ¬ decode x x)
  ... | x , agrees = let
    eq = agrees x
    reject : ¬ decode x x
    reject p = cast eq p p
    in reject (cast (sym eq) reject)

  no-universal-box : (pack : (X : Set (lsuc i)) → X → L)
                     (unpack : (X : Set (lsuc i)) → L → X) →
                     ¬ ((X : Set (lsuc i)) (x : X) → unpack X (pack X x) ≡ x)
  no-universal-box pack unpack round-trip =
    diagonal (unpack Higher)
             (λ P → pack Higher P , λ y → cong (λ f → f y) (round-trip Higher P))
