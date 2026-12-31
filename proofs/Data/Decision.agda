{-# OPTIONS --safe --without-K #-}

module Data.Decision where

open import Foundation
open import Data.Dickson using (Fin; first; more)

private
  variable
    A B : Set
    n : ℕ

accepts : Dec A → Bool
accepts (yes _) = true
accepts (no _) = false

from-yes : (d : Dec A) → accepts d ≡ true → A
from-yes (yes p) _ = p
from-yes (no _) ()

from-no : (d : Dec A) → accepts d ≡ false → ¬ A
from-no (yes _) ()
from-no (no p) _ = p

both : Dec A → Dec B → Dec (A × B)
both (yes a) (yes b) = yes (a , b)
both (no p) _ = no (λ h → p (fst h))
both _ (no q) = no (λ h → q (snd h))

implies : Dec A → Dec B → Dec (A → B)
implies _ (yes b) = yes (λ _ → b)
implies (no p) _ = yes (λ a → abort (p a))
implies (yes a) (no q) = no (λ f → q (f a))

Eq : Set → Set
Eq A = (x y : A) → Dec (x ≡ y)

position? : Eq (Fin n)
position? first first = yes refl
position? first (more j) = no λ ()
position? (more i) first = no λ ()
position? (more i) (more j) with position? i j
... | yes refl = yes refl
... | no p = no λ { refl → p refl }

at? : Eq A → (a : A) (xs : List A) → Dec (At a xs)
at? eq a [] = no λ ()
at? eq a (x ∷ xs) with eq a x
... | yes refl = yes here
... | no p with at? eq a xs
...   | yes h = yes (there h)
...   | no q = no λ where
    here → p refl
    (there h) → q h

All : (A → Set) → List A → Set
All P xs = ∀ {x} → At x xs → P x

prepend : {P : A → Set} {x : A} {xs : List A} → P x → All P xs → All P (x ∷ xs)
prepend p _ here = p
prepend _ ps (there i) = ps i

all? : {P : A → Set} → ((a : A) → Dec (P a)) → (xs : List A) → Dec (All P xs)
all? test [] = yes λ ()
all? test (x ∷ xs) with test x
... | no p = no (λ f → p (f here))
... | yes p with all? test xs
...   | no q = no (λ f → q (λ i → f (there i)))
...   | yes q = yes (prepend p q)

every : {P : Fin n → Set} → ((x : Fin n) → Dec (P x)) → Dec ((x : Fin n) → P x)
every {zero} test = yes λ ()
every {suc n} test with test first
... | no p = no λ f → p (f first)
... | yes p with every (λ i → test (more i))
...   | no q = no λ f → q (λ i → f (more i))
...   | yes q = yes λ where
    first → p
    (more i) → q i
