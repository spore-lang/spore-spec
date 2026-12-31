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

-- Reconstruction of any successful test (including an open one) is
-- supplied by Refinement.recover independently of the coverage proof.
data Outcome (n : Axes) (Γ : Context) : Bool → Result → Result → Set where
  skip : Outcome n Γ false failed failed
  take : ∀ {ρ ξ} → Envs n Γ ρ ξ → Outcome n Γ true (found ρ) (found ξ)

private
  computed : ∀ {o a b i j} k p q → Columns.Picks o a b i j →
    probe (ordered o k p q) (pack k a b) ≡ combine (probe p i) (probe q j)
  computed tuple p q h rewrite Columns.picked h = refl
  computed item p q h rewrite Columns.picked h = refl

  both : Outcome n Γ b r s → Outcome n Δ c t u →
    Outcome n (Γ ++ Δ) (b M.and c) (combine r t) (combine s u)
  both skip _ = skip
  both (take _) skip = skip
  both (take h) (take k) = take (append h k)

  checked : ∀ {o i j i′ j′ m} k → Columns.Picks o x z i j → Columns.Picks o y w i′ j′ →
    m ≡ (b M.and c) → Outcome n Γ b (probe p i) (probe p i′) →
    Outcome n Δ c (probe q j) (probe q j′) →
    let pat = ordered o k p q in
    Outcome n (Γ ++ Δ) m
      (probe pat (pack k x z)) (probe pat (pack k y w))
  checked {p = p} {q = q} k l r refl h e
    rewrite computed k p q l | computed k p q r = both h e

agree : ∀ {l x y} → Fits d a g p Γ l → (h : Related a x y) → Holds g n (mark a x y) →
  Outcome n Γ (M.matches l (view d a h)) (probe p x) (probe p y)
agree (annotation t) h e = agree t h e
agree ignore h e = take nil′
agree capture h e = take (extend h e nil′)
agree (numeral {i = i}) (scalar j) e with E.integer? j i
... | yes refl = take nil′
... | no _ = skip
agree (truth {c = false}) (scalar false) e = take nil′
agree (truth {c = true}) (scalar true) e = take nil′
agree (truth {c = false}) (scalar true) e = skip
agree (truth {c = true}) (scalar false) e = skip
agree {g = g} {n = n} (pair {d = d} {p = pat} {q = rest′} {l = l} {r = r} s p q) (pair′ h k) e
  with route {i = project g first-slot} {j = project g second-slot} {n}
    s h k (subterm {g} {n} e proj₁) (subterm {g} {n} e proj₂)
... | routed _ _ _ _ a b u v x y masks =
  checked {p = pat} {q = rest′} tuple a b (masks (suc d) l r) (agree p u x) (agree q v y)
agree {g = g} {n = n} (in-left l) (first′ h) e = agree l h (subterm {g} {n} e from-l)
agree (in-left _) (second′ _) _ = skip
agree (in-right _) (first′ _) _ = skip
agree {g = g} {n = n} (in-right r) (second′ h) e = agree r h (subterm {g} {n} e from-r)
agree {g = g} {n = n} (leaf l) (tip h) e = agree l h (subterm {g} {n} e payload)
agree (leaf _) (split′ _) _ = skip
agree (fork _) (tip _) _ = skip
agree {g = g} {n = n} (fork r) (split′ h) e = agree r h (subterm {g} {n} e branches)
agree stop empty′ _ = take nil′
agree stop (cell′ _ _) _ = skip
agree (cons _ _ _) empty′ _ = skip
agree {g = g} {n = n} (cons {d = d} {p = pat} {q = rest′} {l = l} {r = r} s p q) (cell′ h k) e
  with route {i = project g first-slot} {j = project g second-slot} {n}
    s h k (subterm {g} {n} e hd) (subterm {g} {n} e tl)
... | routed _ _ _ _ a b u v x y masks =
  checked {p = pat} {q = rest′} item a b (masks d l r) (agree p u x) (agree q v y)
