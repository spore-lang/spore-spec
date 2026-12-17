{-# OPTIONS --safe --without-K #-}

module Levels.NoResizing where

open import Foundation

-- Diagonal obstruction to packing arbitrary higher-universe values into
-- a small carrier. A retraction for all types in Set (lsuc i) would in
-- particular represent L → Set i, whose diagonal below has no code in L.
module Obstruction {i : Level} (L : Set i) where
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
