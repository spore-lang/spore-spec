{-# OPTIONS --safe --without-K #-}

module Data.Array where

open import Foundation
open import Arithmetic.Integer using (ℤ; pos; neg)

private
  variable
    i : Level
    A : Set i

-- Model the source traversal, including the decrement on negative indices.
get-or : List A → ℤ → A → A
get-or [] _ d = d
get-or (x ∷ xs) (pos zero) d = x
get-or (_ ∷ xs) (pos (suc n)) d = get-or xs (pos n) d
get-or (_ ∷ xs) (neg n) d = get-or xs (neg (suc n)) d

hit : (prefix : List A) (x : A) (suffix : List A) (d : A) →
      get-or (prefix ++ (x ∷ suffix)) (pos (length prefix)) d ≡ x
hit [] x suffix d = refl
hit (_ ∷ xs) x suffix d = hit xs x suffix d

past : (xs : List A) (n : ℕ) (d : A) →
       get-or xs (pos (length xs + n)) d ≡ d
past [] n d = refl
past (_ ∷ xs) n d = past xs n d

negative : (xs : List A) (n : ℕ) (d : A) → get-or xs (neg n) d ≡ d
negative [] n d = refl
negative (_ ∷ xs) n d = negative xs (suc n) d
