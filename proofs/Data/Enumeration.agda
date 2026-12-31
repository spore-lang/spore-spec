{-# OPTIONS --safe --without-K #-}

module Data.Enumeration where

open import Foundation
open import Arithmetic.Natural using (suc-inj)
open import Data.Dickson using (Good; step)

private
  variable
    A B : Set

prefix : ∀ {a : A} {us vs} → At a us → At a (us ++ vs)
prefix here = here
prefix (there p) = there (prefix p)

suffix : ∀ {a : A} {vs} → (us : List A) → At a vs → At a (us ++ vs)
suffix [] p = p
suffix (u ∷ us) p = there (suffix us p)

mapped : ∀ {a : A} {us} (f : A → B) → At a us → At (f a) (map f us)
mapped f here = here
mapped f (there p) = there (mapped f p)

cross : List A → List B → List (A × B)
cross [] ys = []
cross (x ∷ xs) ys = map (x ,_) ys ++ cross xs ys

paired : ∀ {a : A} {b : B} {us vs} → At a us → At b vs → At (a , b) (cross us vs)
paired here p = prefix (mapped (_ ,_) p)
paired {vs = vs} (there {y = x} q) p = suffix (map (x ,_) vs) (paired q p)

-- A finite catalogue suffices to rule out arbitrarily many distinct
-- discoveries. No comparison of witnesses or deduplication is needed.
private
  absent : ∀ {x : A} → At x [] → ⊥
  absent ()

  remove : ∀ {x : A} {xs} → At x xs → List A
  remove (here {xs}) = xs
  remove (there {y = y} p) = y ∷ remove p

  shorter : ∀ {x : A} {xs} (p : At x xs) → suc (length (remove p)) ≡ length xs
  shorter here = refl
  shorter (there p) = cong suc (shorter p)

  keep : ∀ {x y : A} {xs} (p : At x xs) → At y xs → ¬ (x ≡ y) → At y (remove p)
  keep here here ne = abort (ne refl)
  keep here (there q) _ = q
  keep (there p) here _ = here
  keep (there p) (there q) ne = there (keep p q ne)

-- Only the spine of the first list drives reduction. The second
-- records which witnesses survive each step of the proof.
distinct : (xs : List A) → Good _≡_ (λ x → At x xs)
distinct {A} xs = go xs xs refl id
  where
  go : ∀ {P : A → Set} (budget pool : List A) → length pool ≡ length budget →
    (∀ {x} → P x → At x pool) → Good _≡_ P
  go [] [] _ sub = step λ x p → abort (absent (sub p))
  go [] (_ ∷ _) () sub
  go (_ ∷ budget) pool e sub = step λ x p →
    go budget (remove (sub p)) (suc-inj (trans (shorter (sub p)) e))
      (λ { (q , ne) → keep (sub p) (sub q) ne })
