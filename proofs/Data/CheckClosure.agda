{-# OPTIONS --safe --without-K #-}

module Data.CheckClosure where

open import Foundation
open import Data.Dickson using (Fin)
open import Data.Matrix
open import Data.SizeChange
open import Data.Decision

private
  variable
    m n : ℕ
    A : Set

grade? : Eq Grade
grade? unknown unknown = yes refl
grade? unknown weak = no λ ()
grade? unknown strong = no λ ()
grade? weak unknown = no λ ()
grade? weak weak = yes refl
grade? weak strong = no λ ()
grade? strong unknown = no λ ()
grade? strong weak = no λ ()
grade? strong strong = yes refl

tail : Row A (suc n) → Row A n
tail (cons _ xs) = xs

row? : Eq A → Eq (Row A n)
row? eq nil nil = yes refl
row? eq (cons a x) (cons b y) with eq a b
... | no p = no λ { refl → p refl }
... | yes refl with row? eq x y
...   | no p = no λ e → p (cong tail e)
...   | yes refl = yes refl

matrix? : Eq (Matrix n)
matrix? = row? (row? grade?)

Table : ℕ → ℕ → Set
Table m n = Fin m → Fin m → List (Matrix n)

module Verify {m n} (table : Table m n) where
  -- This validates supplied finite closure data by enumeration.
  -- It does not trust a report that a saturation loop has terminated.
  Composes : Set
  Composes = ∀ a b c → All (λ M → All (λ N → At (M ∙ N) (table a c)) (table b c)) (table a b)

  Decreases : Set
  Decreases = ∀ a → All (λ M → M ∙ M ≡ M → Strict M) (table a a)

  decreases? : Dec Decreases
  decreases? =
    every λ a → all? (λ M → implies (matrix? (M ∙ M) M) (strict? M)) (table a a)

  verify : Dec (Composes × Decreases)
  verify = both
    (every λ a → every λ b → every λ c →
      all? (λ M → all? (λ N → at? matrix? (M ∙ N) (table a c)) (table b c)) (table a b))
    decreases?

  certificate : Composes × Decreases → Closure (Fin m) n
  certificate (comp , dec) = record
    { edges = table
    ; closed = λ {a} {b} {c} p q → comp a b c p q
    ; loops = λ {a} → dec a
    }

  extract : accepts verify ≡ true → Closure (Fin m) n
  extract = certificate ∘ from verify
    where
    from : {P : Set} → (d : Dec P) → accepts d ≡ true → P
    from (yes p) _ = p
    from (no _) ()

private
  decreasing : Table 1 1
  decreasing _ _ = cons (cons strong nil) nil ∷ []

  strict-loop : accepts (Verify.verify decreasing) ≡ true
  strict-loop = refl

  -- The only strict edge maps argument 0 to argument 1. It cannot
  -- continue through a second call. Its square is all unknown.
  cross empty : Matrix 2
  cross = cons (cons unknown (cons strong nil)) (cons (cons unknown (cons unknown nil)) nil)
  empty = cons (cons unknown (cons unknown nil)) (cons (cons unknown (cons unknown nil)) nil)

  incomplete bad : Table 1 2
  incomplete _ _ = cross ∷ []
  bad _ _ = cross ∷ empty ∷ []

  missing-composition : accepts (Verify.verify incomplete) ≡ false
  missing-composition = refl

  missing-descent : accepts (Verify.verify bad) ≡ false
  missing-descent = refl
