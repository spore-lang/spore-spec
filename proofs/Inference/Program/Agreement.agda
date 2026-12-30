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

private
  variable
    n : Mark
    d : ℕ
    Γ Δ : Context
    a : Ty
    g : Grade
    p : Pattern
    b c : Bool
    r s t u : Result

data Outcome (n : Mark) (Γ : Context) : Bool → Result → Result → Set where
  skip : Outcome n Γ false failed failed
  take : ∀ {ρ ξ} → Envs n Γ ρ ξ → Outcome n Γ true (found ρ) (found ξ)

private
  both : Outcome n Γ b r s → Outcome n Δ c t u →
    Outcome n (Γ ++ Δ) (b M.and c) (combine r t) (combine s u)
  both skip _ = skip
  both (take _) skip = skip
  both (take h) (take k) = take (append h k)

  literal : ∀ b → Outcome n [] b (literal-result b) (literal-result b)
  literal false = skip
  literal true = take nil′

agree : ∀ {l x y} → Fits d a g p Γ l → (h : Related a x y) → Holds g n (mark a x y) →
  Outcome n Γ (M.matches l (view d a h)) (probe p x) (probe p y)
agree (annotation t) h e = agree t h e
agree ignore h e = take nil′
agree capture h e = take (extend h e nil′)
agree (numeral {i = i}) (scalar j) e = literal (M.matches (M.int i) j)
agree (truth {c = c}) (scalar b) e = literal (M.matches (M.bool c) b)
agree {g = g} (pair l r) (pair′ h k) e = both
  (agree l h (subterm {g} e (step′ proj₁)))
  (agree r k (subterm {g} e (step′ proj₂)))
agree {g = g} (in-left l) (first′ h) e = agree l h (subterm {g} e (step′ from-l))
agree (in-left _) (second′ _) _ = skip
agree (in-right _) (first′ _) _ = skip
agree {g = g} (in-right r) (second′ h) e = agree r h (subterm {g} e (step′ from-r))
agree {g = g} (leaf l) (tip h) e = agree l h (subterm {g} e (step′ payload))
agree (leaf _) (split′ _) _ = skip
agree (fork _) (tip _) _ = skip
agree {g = g} (fork r) (split′ h) e = agree r h (subterm {g} e (step′ branches))
agree stop empty′ _ = take nil′
agree stop (cell′ _ _) _ = skip
agree (cons _ _) empty′ _ = skip
agree {g = g} (cons l r) (cell′ h k) e = both
  (agree l h (subterm {g} e (step′ hd)))
  (agree r k (subterm {g} e (step′ tl)))
