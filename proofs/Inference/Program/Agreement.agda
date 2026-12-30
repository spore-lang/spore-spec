{-# OPTIONS --safe --without-K #-}

-- Connect operational tests to the coverage proof. On related inputs
-- every well-typed pattern decides, agrees on its answer and recovers
-- exactly its typing telescope, with all promised structural descents.
open import Inference.Program.Syntax

module Inference.Program.Agreement {Name : Set} (D : Language.Program Name) where

open import Foundation
open Language Name
open import Inference.Program.Patterns
open import Inference.Program.Match Name
open import Inference.Program.Rank D
import Evidence.Matrix as M
import Evidence.Decision as E
import Inference.Program.Refinement Name as R

private
  variable
    n : Axes
    d : ℕ
    Γ Δ : Context
    a : Ty
    g : Origin
    p q : Pattern
    x y z w : Value
    b c : Bool
    r s t u : Result

-- The bindings used to enter the arm must also reconstruct its two
-- subjects. This includes bindings introduced by a guard.
data Outcome (n : Axes) (Γ : Context) (p : Pattern) (x y : Value) : Bool → Result → Result → Set where
  skip : Outcome n Γ p x y false failed failed
  take : ∀ {ρ ξ} → Envs n Γ ρ ξ → R.Equation p x ρ → R.Equation p y ξ →
    Outcome n Γ p x y true (found ρ) (found ξ)

private
  -- Coverage combines columns in declaration order. Short-circuiting
  -- and binding use test order, including when the second slot is first.
  mask : ∀ o b c → (b M.and c) ≡ arrange o M._and_ b c
  mask direct-order _ _ = refl
  mask reverse-order false false = refl
  mask reverse-order false true = refl
  mask reverse-order true false = refl
  mask reverse-order true true = refl

  both : ∀ {k} o → Outcome n Γ p x y b r s → Outcome n Δ q z w c t u →
    Outcome n (Γ ++ Δ) (ordered o k p q) (arrange o (pack k) x z) (arrange o (pack k) y w)
      (arrange o M._and_ b c) (combine r t) (combine s u)
  both {c = c} o skip _ rewrite sym (mask o false c) = skip
  both o (take _ _ _) skip rewrite sym (mask o true false) = skip
  both o (take h l r) (take k v w) rewrite sym (mask o true true) =
    take (append h k) (R.pack′ o l v) (R.pack′ o r w)

  tagged : ∀ {k} → Outcome n Γ p x y b r s →
    Outcome n Γ (tag k p) (wrap k x) (wrap k y) b r s
  tagged skip = skip
  tagged (take h l r) = take h (R.wrap′ l) (R.wrap′ r)

  annotated′ : Outcome n Γ p x y b r s → Outcome n Γ (annotated a p) x y b r s
  annotated′ skip = skip
  annotated′ (take h l r) = take h (R.annotate l) (R.annotate r)

agree : ∀ {l x y} → Fits d a g p Γ l → (h : Related a x y) → Holds g n (mark a x y) →
  Outcome n Γ p x y (M.matches l (view d a h)) (probe p x) (probe p y)
agree (annotation t) h e = annotated′ (agree t h e)
agree ignore h e = take nil′ R.ignored R.ignored
agree capture h e = take (extend h e nil′) R.bound R.bound
agree (numeral {i = i}) (scalar j) e with E.integer? j i
... | yes refl = take nil′ R.integer-test R.integer-test
... | no _ = skip
agree (truth {c = false}) (scalar false) e = take nil′ R.boolean-test R.boolean-test
agree (truth {c = true}) (scalar true) e = take nil′ R.boolean-test R.boolean-test
agree (truth {c = false}) (scalar true) e = skip
agree (truth {c = true}) (scalar false) e = skip
agree {g = g} {n = n} (pair direct-order l r) (pair′ h k) e = both direct-order
  (agree l h (subterm {g} {n} e proj₁))
  (agree r k (subterm {g} {n} e proj₂))
agree {g = g} {n = n} (pair reverse-order l r) (pair′ h k) e = both reverse-order
  (agree r k (subterm {g} {n} e proj₂))
  (agree l h (subterm {g} {n} e proj₁))
agree {g = g} {n = n} (in-left l) (first′ h) e = tagged (agree l h (subterm {g} {n} e from-l))
agree (in-left _) (second′ _) _ = skip
agree (in-right _) (first′ _) _ = skip
agree {g = g} {n = n} (in-right r) (second′ h) e = tagged (agree r h (subterm {g} {n} e from-r))
agree {g = g} {n = n} (leaf l) (tip h) e = tagged (agree l h (subterm {g} {n} e payload))
agree (leaf _) (split′ _) _ = skip
agree (fork _) (tip _) _ = skip
agree {g = g} {n = n} (fork r) (split′ h) e = tagged (agree r h (subterm {g} {n} e branches))
agree stop empty′ _ = take nil′ R.nil-test R.nil-test
agree stop (cell′ _ _) _ = skip
agree (cons direct-order _ _) empty′ _ = skip
agree (cons reverse-order _ _) empty′ _ = skip
agree {g = g} {n = n} (cons direct-order l r) (cell′ h k) e = both direct-order
  (agree l h (subterm {g} {n} e hd))
  (agree r k (subterm {g} {n} e tl))
agree {g = g} {n = n} (cons reverse-order l r) (cell′ h k) e = both reverse-order
  (agree r k (subterm {g} {n} e tl))
  (agree l h (subterm {g} {n} e hd))
