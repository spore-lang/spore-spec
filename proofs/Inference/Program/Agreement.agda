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
open import Inference.Program.Routing D using (route; routed)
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
  computed : ∀ {o a b i j} k p q → Columns.Picks o a b i j →
    probe (ordered o k p q) (pack k a b) ≡ combine (probe p i) (probe q j)
  computed tuple p q h rewrite Columns.picked h = refl
  computed item p q h rewrite Columns.picked h = refl

  -- Reassemble both original subjects in declaration order. Captures
  -- are appended in test order and carry the permuted field origins.
  both : ∀ {o k i j i′ j′} → Columns.Picks o x z i j → Columns.Picks o y w i′ j′ →
    Outcome n Γ p i i′ b r s → Outcome n Δ q j j′ c t u →
    Outcome n (Γ ++ Δ) (ordered o k p q) (pack k x z) (pack k y w)
      (b M.and c) (combine r t) (combine s u)
  both _ _ skip _ = skip
  both _ _ (take _ _ _) skip = skip
  both a b (take h l r) (take k v w) = take (append h k) (R.pack′ a l v) (R.pack′ b r w)

  checked : ∀ {o i j i′ j′ m} k → Columns.Picks o x z i j → Columns.Picks o y w i′ j′ →
    m ≡ (b M.and c) → Outcome n Γ p i i′ b (probe p i) (probe p i′) →
    Outcome n Δ q j j′ c (probe q j) (probe q j′) →
    let pat = ordered o k p q in
    Outcome n (Γ ++ Δ) pat (pack k x z) (pack k y w) m
      (probe pat (pack k x z)) (probe pat (pack k y w))
  checked {p = p} {q = q} k l r refl h e
    rewrite computed k p q l | computed k p q r = both l r h e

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
agree {g = g} {n = n} (pair {d = d} {l = l} {r = r} s p q) (pair′ h k) e
  with route {i = project g first-slot} {j = project g second-slot} {n}
    s h k (subterm {g} {n} e proj₁) (subterm {g} {n} e proj₂)
... | routed _ _ _ _ a b u v x y masks =
  checked tuple a b (masks (suc d) l r) (agree p u x) (agree q v y)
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
agree (cons _ _ _) empty′ _ = skip
agree {g = g} {n = n} (cons {d = d} {l = l} {r = r} s p q) (cell′ h k) e
  with route {i = project g first-slot} {j = project g second-slot} {n}
    s h k (subterm {g} {n} e hd) (subterm {g} {n} e tl)
... | routed _ _ _ _ a b u v x y masks =
  checked item a b (masks d l r) (agree p u x) (agree q v y)
