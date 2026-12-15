{-# OPTIONS --safe --without-K #-}

open import Foundation
open import Inference.Unique using (DecEq)

-- A cell is a (row variable, label) pair. After removing known labels
-- and deduplicating the remaining variables in each callback inclusion,
-- a required label is either forced into one row or has alternatives.
module Inference.Rows (Cell : Set) (eq : DecEq Cell) where

data Clause : Set where
  force : Cell → Clause
  choose : (a b : Cell) → ¬ (a ≡ b) → List Cell → Clause

Row : Set₁
Row = Cell → Set

infix 4 _⊆_
_⊆_ : Row → Row → Set
P ⊆ Q = (x : Cell) → P x → Q x

Some : Row → List Cell → Set
Some P [] = ⊥
Some P (x ∷ xs) = P x ⊎ Some P xs

Holds : Row → Clause → Set
Holds P (force x) = P x
Holds P (choose x y ne more) = Some P (x ∷ y ∷ more)

Solves : List Clause → Row → Set
Solves cs P = ∀ c → At c cs → Holds P c

record Least (cs : List Clause) (P : Row) : Set₁ where
  constructor minimum
  field
    meets : Solves cs P
    below : (Q : Row) → Solves cs Q → P ⊆ Q

open Least

forced : List Clause → Row
forced cs x = At (force x) cs

forced? : (cs : List Clause) (x : Cell) → Dec (forced cs x)
forced? [] x = no λ ()
forced? (force y ∷ cs) x with eq x y | forced? cs x
... | yes refl | _ = yes here
... | _ | yes h = yes (there h)
... | no ne | no bad = no λ { here → ne refl ; (there p) → bad p }
forced? (choose a b ne rest ∷ cs) x with forced? cs x
... | yes p = yes (there p)
... | no bad = no λ { (there p) → bad p }

lower : (cs : List Clause) (P : Row) → Solves cs P → forced cs ⊆ P
lower cs P ok x p = ok (force x) p

-- If x is not forced, selecting every cell except x is a model. This
-- supplies a constructive countermodel for every unforced component.
omit : Cell → Row
omit x y = ¬ (y ≡ x)

countermodel : ∀ {cs x} → ¬ forced cs x → Solves cs (omit x)
countermodel {cs} {x} free (force y) at = λ eq → free (subst (forced cs) eq at)
countermodel {x = x} free (choose a b ne more) at with eq a x
... | no diff = inl diff
... | yes refl = inr (inl (λ h → ne (sym h)))

necessary : ∀ {cs P} → Least cs P → P ⊆ forced cs
necessary {cs} l x p with forced? cs x
... | yes h = h
... | no bad = abort (below l (omit x) (countermodel bad) x p refl)

map-some : ∀ {P Q} → P ⊆ Q → (xs : List Cell) → Some P xs → Some Q xs
map-some sub (x ∷ xs) (inl p) = inl (sub x p)
map-some sub (x ∷ xs) (inr ps) = inr (map-some sub xs ps)

monotone : ∀ {cs P Q} → P ⊆ Q → Solves cs P → Solves cs Q
monotone sub ok (force a) p = sub a (ok (force a) p)
monotone sub ok c@(choose a b ne xs) p = map-some sub (a ∷ b ∷ xs) (ok c p)

unique : ∀ {cs P Q} → Least cs P → Least cs Q → (P ⊆ Q) × (Q ⊆ P)
unique p q = below p _ (meets q) , below q _ (meets p)

some? : (cs : List Clause) (xs : List Cell) → Dec (Some (forced cs) xs)
some? cs [] = no id
some? cs (x ∷ xs) with forced? cs x | some? cs xs
... | yes h | _ = yes (inl h)
... | _ | yes h = yes (inr h)
... | no h | no k = no λ { (inl p) → h p ; (inr q) → k q }

holds? : (cs : List Clause) (c : Clause) → Dec (Holds (forced cs) c)
holds? cs (force x) = forced? cs x
holds? cs (choose a b ne xs) = some? cs (a ∷ b ∷ xs)

all? : (cs ds : List Clause) → Dec (Solves ds (forced cs))
all? cs [] = yes (λ _ ())
all? cs (d ∷ ds) with holds? cs d | all? cs ds
... | yes h | yes rest = yes λ { .d here → h ; c (there i) → rest c i }
... | no bad | _ = no λ sol → bad (sol d here)
... | _ | no bad = no λ sol → bad (λ c i → sol c (there i))

solve : (cs : List Clause) → Dec (Σ Row (Least cs))
solve cs with all? cs cs
... | yes ok = yes (forced cs , minimum ok (lower cs))
... | no bad = no λ { (P , l) → bad (monotone (necessary l) (meets l)) }
