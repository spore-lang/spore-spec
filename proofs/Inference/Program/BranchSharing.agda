{-# OPTIONS --safe --without-K #-}

-- Keep a source occurrence for each equality actually used during
-- conversion. Two equal result types, or two calls with the same
-- decreasing data argument, do not justify identifying their answers.
module Inference.Program.BranchSharing where

open import Foundation
open import Evidence.Decision using (Choice; hit; miss; nat?; then-match)
open import Evidence.Matrix using (gather)
open import Data.Decision using (All; Eq)
open import Inference.Program.Branch
import Inference.Program.Operands as O

private
  variable
    A : Set
    root b : Code A

module Paths {A : Set} (m : Mode) (root : Code A) where
  Occurrence = Σ (List A) λ ts → Σ O.Change λ c → Site ts c root
  Slot = Choice Occurrence
  Pair = Slot × Slot

  Into : Code A → Set
  Into b = ∀ {ts c} → Site ts c b → Site ts c root

  advance : Mode → List Slot → List Slot
  advance direct xs = xs ++ (miss ∷ [])
  advance optional xs = xs

  demand : Mode → Binding → List Slot → Slot → List Pair → List Pair
  demand _ (own _) _ _ rest = rest
  demand direct (repeated i) xs y rest = (O.get miss xs i , y) ∷ rest
  demand optional (repeated _) _ _ rest = (miss , miss) ∷ rest

  opening : ℕ → ℕ → List Slot → List Pair → List Pair
  opening i j xs rest with nat? i j
  ... | yes _ = rest
  ... | no _ = (O.get miss xs i , O.get miss xs j) ∷ rest

  -- Saved direct variables count lets as well. An unopened sum has
  -- its own number space and can occur in either row of a later case.
  needs : ∀ (b : Code A) → Into b → List Slot → List Pair
  needs (give _) _ _ = []
  needs (give-sum _) _ _ = []
  needs nothing _ _ = []
  needs (define _ t) f xs = needs t (λ i → f (after i)) (advance m xs)
  needs (request p ts c t) f xs =
    let y = hit (ts , c , f this)
    in demand m p xs y (needs t (λ i → f (next i)) (xs ++ (y ∷ [])))
  needs (bind-from i j _ _ _ t) f xs =
    opening i j xs (needs t (λ k → f (joined k)) xs)
  needs (inspect-from i j _ l r) f xs = opening i j xs
    (needs l (λ k → f (first k)) xs ++ needs r (λ k → f (second k)) xs)

  obligations = needs root (λ i → i) []

  SameCall : Pair → Set
  SameCall (hit (ts , c , _) , hit (us , d , _)) = (ts ≡ us) × (c ≡ d)
  SameCall _ = ⊥

  Linked = All SameCall obligations

private
  _>>=_ = then-match

  list : ∀ {X : Set} → (∀ x y → Choice (_≡_ {A = X} x y)) → ∀ xs ys → Choice (_≡_ {A = List X} xs ys)
  list eq [] [] = hit refl
  list eq (x ∷ xs) (y ∷ ys) = do
    refl ← eq x y
    refl ← list eq xs ys
    hit refl
  list _ _ _ = miss

  test : ∀ {P : Set} → Dec P → Choice P
  test (yes p) = hit p
  test (no _) = miss

  body : ∀ x y → Choice (_≡_ {A = O.Body} x y)
  body (O.ref i) (O.ref j) = do refl ← test (nat? i j) ; hit refl
  body (O.lambda x) (O.lambda y) = do refl ← test (O.same x y) ; hit refl
  body _ _ = miss

  family : ∀ x y → Choice (_≡_ {A = O.FamilyBody} x y)
  family (O.named i) (O.named j) = do refl ← test (nat? i j) ; hit refl
  family (O.computed xs) (O.computed ys) = do refl ← test (O.agree xs ys) ; hit refl
  family _ _ = miss

  families : ∀ x y → Choice (_≡_ {A = O.Families} x y)
  families O.retain O.retain = hit refl
  families (O.redirect O.constant xs) (O.redirect O.constant ys) = do refl ← list family xs ys ; hit refl
  families (O.redirect O.inherit xs) (O.redirect O.inherit ys) = do refl ← list family xs ys ; hit refl
  families _ _ = miss

-- Shared with the independent concrete reader.
change : ∀ x y → Choice (_≡_ {A = O.Change} x y)
change O.preserve O.preserve = hit refl
change (O.supply a xs fs) (O.supply b ys gs) = do
  refl ← families a b
  refl ← test (O.agree xs ys)
  refl ← list body fs gs
  hit refl
change _ _ = miss

check : Eq (List A) → ∀ m (t : Code A) → Choice (Paths.Linked m t)
check eq m t = gather same obligations
  where
  open Paths m t
  same : ∀ i → Choice (SameCall i)
  same (hit (xs , c , _) , hit (ys , d , _)) = do
    p ← test (eq xs ys)
    q ← change c d
    hit (p , q)
  same _ = miss

-- A client may edit arbitrary occurrences independently. Where
-- conversion uses equality, it must preserve just that equality.
module Meaning {ℓ} {X : Set ℓ} (m : Mode) (root : Code A)
    (answer : Paths.Occurrence m root → Choice X) where
  open Paths m root public

  SameAnswer : Pair → Set ℓ
  SameAnswer (hit i , hit j) = answer i ≡ answer j
  SameAnswer _ = (answer ≡ answer) × ⊥

  Satisfies : List Pair → Set ℓ
  Satisfies qs = ∀ {p} → At p qs → SameAnswer p

  -- A pair of occurrences has to denote precisely the same request
  -- to obtain this equation from purity.
  follows : (∀ {ts c} (i j : Site ts c root) → answer (ts , c , i) ≡ answer (ts , c , j)) →
    Linked → Satisfies obligations
  follows same links i = from-call _ (links i)
    where
    from-call : ∀ q → SameCall q → SameAnswer q
    from-call (hit (_ , _ , x) , hit (_ , _ , y)) (refl , refl) = same x y
    from-call (miss , _) ()
    from-call (hit _ , miss) ()
