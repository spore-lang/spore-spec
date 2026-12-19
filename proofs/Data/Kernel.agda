{-# OPTIONS --safe --without-K --two-level #-}

module Data.Kernel where

open import Syntax
open import Model using (Env; sound)
import Data.Induction as D
import Foundation as F
open import Foundation using (_≡_; tt; ⊥)

-- The item case receives both the original tail and the hypothesis for
-- that very tail. Computing the length uses the latter, not a new call.
length : Tm Γ (List A) → Tm Γ Nat
length xs = cast (sub-Nat _) (list-induction Nat
  (cast (rev (sub-Nat _)) zero)
  (cast (rev (sub-Nat _)) (suc (cast (chain (under (sub-Nat wk) wk) (sub-Nat wk)) top))) xs)

length-correct : (xs : Tm Γ (List A)) (ρ : Env Γ) → sound (length xs) ρ ≡ F.length (sound xs ρ)
length-correct {A = A} xs ρ = go (sound xs ρ)
  where
  go : (ys : F.List (Model.interpret A ρ)) →
       D.list-elim (λ _ → F.ℕ) 0 (λ _ _ n → F.suc n) ys ≡ F.length ys
  go F.[] = F.refl
  go (x F.∷ ys) = F.cong F.suc (go ys)

-- A leaf has no child, hence the child function is empty elimination.
Tree : Ty Γ lzero
Tree = W Nat Empty

leaf : Tm Γ Nat → Tm Γ Tree
leaf n = sup n (cast (rev (unfold-children n)) (lam (abort
  (cast (chain (under (sub-Empty _) wk) (sub-Empty wk)) top))))

root : Tm Γ Tree → Tm Γ Nat
root t = cast (sub-Nat _) (w-induction Nat
  (cast (rev (sub-Nat _))
    (cast (sub-Nat wk) (cast (sub-Nat wk) (cast (sub-Nat wk) top ⟨ wk ⟩) ⟨ wk ⟩))) t)

root-leaf : (n : Tm Γ Nat) (ρ : Env Γ) → sound (root (leaf n)) ρ ≡ sound n ρ
root-leaf n ρ = F.refl

-- A tree in which every label demands a child would give an infinite
-- descent. The induction hypothesis is a function on child indices.
no-bottomless-tree : {X : Set i} {Y : X → Set j} →
                     ((x : X) → Y x) → D.W X Y → ⊥
no-bottomless-tree child = D.w-elim (λ _ → ⊥) (λ x _ ih → ih (child x))
