{-# OPTIONS --safe --without-K #-}

-- Compute the least table closed under positive path composition.
-- A missing composite is both a new edge and a proof of progress.
module Data.Saturation where

open import Foundation
open import Data.Dickson using (Fin; first; more; Good; step)
open import Data.Enumeration using (cross; paired; mapped; distinct)
open import Data.Matrix using (Matrix; _∙_)
open import Data.SizeChange using (Strict; strict?)
import Data.Matrix as M
import Data.Decision as C
import Data.CheckClosure as CC

private
  variable
    m n : ℕ
    X Y : Set

names : ∀ m → List (Fin m)
names zero = []
names (suc m) = first ∷ map more (names m)

listed : ∀ {m} (f : Fin m) → At f (names m)
listed first = here
listed (more f) = there (mapped more (listed f))

Includes : CC.Table m n → CC.Table m n → Set
Includes t u = ∀ i j → C.All (λ A → At A (u i j)) (t i j)

Certifies : CC.Table m n → CC.Table m n → Set
Certifies t u = Includes t u × CC.Verify.Composes u × CC.Verify.Decreases u

private
  rows : List X → ∀ n → List (M.Row X n)
  rows xs zero = M.nil ∷ []
  rows xs (suc n) = map (λ (x , r) → M.cons x r) (cross xs (rows xs n))

  present : ∀ (xs : List X) → (∀ x → At x xs) → ∀ (r : M.Row X n) → At r (rows xs n)
  present xs h M.nil = here
  present xs h (M.cons x r) = mapped (λ (x , r) → M.cons x r) (paired (h x) (present xs h r))

  grades = M.unknown ∷ M.weak ∷ M.strong ∷ []
  grade : ∀ x → At x grades
  grade M.unknown = here
  grade M.weak = there here
  grade M.strong = there (there here)

  Edge : ℕ → ℕ → Set
  Edge m n = Fin m × Fin m × Matrix n

  edges : ∀ m n → List (Edge m n)
  edges m n = cross (names m) (cross (names m) (rows (rows grades n) n))

  catalogued : ∀ (e : Edge m n) → At e (edges m n)
  catalogued {n = n} (i , j , A) =
    paired (listed i) (paired (listed j) (present (rows grades n) (present grades grade) A))

  position? : C.Eq (Fin m)
  position? first first = yes refl
  position? first (more j) = no λ ()
  position? (more i) first = no λ ()
  position? (more i) (more j) with position? i j
  ... | yes refl = yes refl
  ... | no p = no λ { refl → p refl }

  Has : CC.Table m n → Edge m n → Set
  Has t (i , j , A) = At A (t i j)

  add : CC.Table m n → Edge m n → CC.Table m n
  add t (i , j , A) a b with position? a i | position? b j
  ... | yes _ | yes _ = A ∷ t a b
  ... | no _ | _ = t a b
  ... | yes _ | no _ = t a b

  keep : ∀ t (e : Edge m n) → Includes t (add t e)
  keep t (i , j , A) a b with position? a i | position? b j
  ... | yes _ | yes _ = there
  ... | no _ | _ = id
  ... | yes _ | no _ = id

  added : ∀ t (e : Edge m n) → Has (add t e) e
  added t (i , j , A) with position? i i | position? j j
  ... | yes _ | yes _ = here
  ... | no p | _ = abort (p refl)
  ... | yes _ | no p = abort (p refl)

  extend : ∀ t (e : Edge m n) u → Includes t u → Has u e → Includes (add t e) u
  extend t (i , j , A) u sub h a b with position? a i | position? b j
  ... | yes refl | yes refl = λ where
    here → h
    (there p) → sub a b p
  ... | no _ | _ = sub a b
  ... | yes _ | no _ = sub a b

  Gap : CC.Table m n → Set
  Gap {m} {n} t = Σ (Edge m n) λ e →
    (¬ Has t e) × (∀ u → Includes t u → CC.Verify.Composes u → Has u e)

  -- Inspect the same triples and pairs as CheckClosure. If a test
  -- fails retain the actual missing entry, not just a negation.
  scan : ∀ {P : X → Set} (xs : List X) →
    (∀ x → At x xs → P x ⊎ Y) → C.All P xs ⊎ Y
  scan [] k = inl (λ ())
  scan (x ∷ xs) k with k x here
  ... | inr gap = inr gap
  ... | inl p with scan xs (λ y q → k y (there q))
  ...   | inr gap = inr gap
  ...   | inl q = inl λ where
    here → p
    (there h) → q h

  every : ∀ {P : Fin m → Set} → (∀ i → P i ⊎ Y) → (∀ i → P i) ⊎ Y
  every {m = zero} k = inl (λ ())
  every {m = suc m} k with k first
  ... | inr gap = inr gap
  ... | inl p with every (λ i → k (more i))
  ...   | inr gap = inr gap
  ...   | inl q = inl λ where
    first → p
    (more i) → q i

  inspect : ∀ (t : CC.Table m n) → CC.Verify.Composes t ⊎ Gap t
  inspect t = every λ i → every λ j → every λ k →
    scan (t i j) λ A p → scan (t j k) λ B q → compose i j k A B p q
    where
    compose : ∀ i j k A B → At A (t i j) → At B (t j k) → At (A ∙ B) (t i k) ⊎ Gap t
    compose i j k A B p q with C.at? CC.matrix? (A ∙ B) (t i k)
    ... | yes h = inl h
    ... | no ne = inr ((i , k , A ∙ B) , ne , λ u sub c → c i j k (sub i j p) (sub j k q))

record Least {m n} (t : CC.Table m n) : Set where
  constructor found
  field
    table : CC.Table m n
    included : Includes t table
    composed : CC.Verify.Composes table
    least : ∀ u → Includes t u → CC.Verify.Composes u → Includes table u

private
  -- Every later gap is also absent now, and cannot be the one
  -- we just filled. This is the same descending-sequence principle
  -- used for the semantic termination argument.
  fill : ∀ {P : Edge m n → Set} t → Good _≡_ P →
    (∀ e → ¬ Has t e → P e) → Least t
  fill t (step next) fresh with inspect t
  ... | inl closed = found t (λ _ _ → id) closed (λ _ sub _ → sub)
  ... | inr (e , absent , required) with
    fill (add t e) (next e (fresh e absent))
      (λ { a@(i , j , _) missing →
        fresh a (λ h → missing (keep t e i j h)) ,
        (λ eq → missing (subst (Has (add t e)) eq (added t e))) })
  ...   | found result sub closed least =
    found result (λ i j p → sub i j (keep t e i j p)) closed
      (λ u inc comp → least u (extend t e u inc (required u inc comp)) comp)

complete : ∀ (t : CC.Table m n) → Least t
complete {m} {n} t = fill t (distinct (edges m n)) (λ e _ → catalogued e)

saturate : CC.Table m n → CC.Table m n
saturate t = Least.table (complete t)

-- Checking a supplied table can fail because the table is incomplete.
-- At the least fixed point a failure rules out *all* certificates.
decide : ∀ (t : CC.Table m n) → Dec (Σ _ (Certifies t))
decide t with complete t
... | found table sub closed least with CC.Verify.decreases? table
...   | yes h = yes (table , sub , closed , h)
...   | no p = no λ { (u , inc , comp , dec) →
  p (λ i h → dec i (least u inc comp i i h)) }

module Refutation {m n} (t : CC.Table m n) (i : Fin m) where
  Bad : Matrix n → Set
  Bad A = At A (saturate t i i) × (A ∙ A ≡ A) × (¬ Strict A)

  bad? : ∀ A → Dec (Bad A)
  bad? A = C.both (C.at? CC.matrix? A (saturate t i i))
    (C.both (CC.matrix? (A ∙ A) A) (absent (strict? A)))
    where
    absent : ∀ {P : Set} → Dec P → Dec (¬ P)
    absent (no p) = yes p
    absent (yes p) = no λ q → q p

  impossible : ∀ A → Bad A → ¬ (Σ _ (Certifies t))
  impossible A (at-i , idem , flat) (u , sub , comp , decreases) =
    flat (decreases i (Least.least (complete t) u sub comp i i at-i) idem)

private
  -- Both calls move a strict substructure to input 1. Only the
  -- first returns input 1 to input 0 on the following iteration.
  open M using (Grade; cons; nil; unknown; weak; strong)
  move : Grade → CC.Table 1 2
  move g _ _ = cons (cons unknown (cons strong nil)) (cons (cons g (cons unknown nil)) nil) ∷ []

  alternating : C.accepts (decide (move weak)) ≡ true
  alternating = refl

  reset : C.accepts (decide (move unknown)) ≡ false
  reset = refl
