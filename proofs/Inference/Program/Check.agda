{-# OPTIONS --safe --without-K #-}

open import Foundation
open import Data.Dickson using (Fin; first; more)
open import Inference.Program.Syntax
open import Inference.Program.Flow using (Table; module Edges)

module Inference.Program.Check {m : ℕ} (D : Language.Program (Fin m)) (direct : Table m) where

open Language (Fin m)
open Edges direct
open import Inference.Program.Patterns
open Scope {Fin m}
open import Inference.Program.Typing D direct
import Evidence.Coverage as C
import Evidence.Matrix as M

private
  _>>=_ = then-match

  licensed : ∀ s f g → Choice (License s f g)
  licensed miss _ _ = hit tt
  licensed (hit h) f gs = license h f gs

  exhaustive : ∀ {s} (ms : List (M.Pattern s)) → Choice (C.Covers M.any ms)
  exhaustive ms with C.Check.decide M.any ms
  ... | inl p = hit p
  ... | inr _ = miss

  lookup : ∀ s Γ i → Choice (Σ Ty (Has s Γ (var i)))
  lookup s Γ i with at i Γ in p
  ... | hit (a , _) = hit (a , local p)
  ... | miss = miss

  expect : ∀ {s Γ t} → Choice (Σ Ty (Has s Γ t)) → ∀ b → Choice (Has s Γ t b)
  expect u b = do
    a , h ← u
    refl ← type-equal a b
    hit h

mutual
  infer : ∀ s Γ t → Choice (Σ Ty (Has s Γ t))
  infer s Γ (var i) = lookup s Γ i
  infer s Γ (integer _) = hit (_ , num)
  infer s Γ (bit _) = hit (_ , bit′)
  infer s Γ sole = hit (_ , single)
  infer s Γ (nil _) = hit (_ , empty-list)
  infer s Γ (put tuple x y) = do
    _ , l ← infer s Γ x
    _ , r ← infer s Γ y
    hit (_ , tuple′ l r)
  infer s Γ (put item x y) = do
    a , l ← infer s Γ x
    r ← expect (infer s Γ y) (list a)
    hit (_ , item′ l r)
  infer s Γ (inject left b x) = do
    _ , h ← infer s Γ x
    hit (_ , left′ h)
  infer s Γ (inject right a x) = do
    _ , h ← infer s Γ x
    hit (_ , right′ h)
  infer s Γ (grow a i left x) = do
    h ← expect (infer s Γ x) a
    hit (_ , leaf′ h)
  infer s Γ (grow a i right x) = do
    h ← expect (infer s Γ x) (i ⇒ tree a i)
    hit (_ , fork′ h)
  infer s Γ (lam a t) = do
    _ , h ← infer s ((a , free) ∷ Γ) t
    hit (_ , abstract′ h)
  infer s Γ (app x y) = do
    (a ⇒ b) , h ← infer s Γ x
      where _ → miss
    k ← expect (infer s Γ y) a
    hit (_ , apply′ h k)
  infer s Γ (let-in x t) = do
    a , h ← infer s Γ x
    _ , k ← infer s ((a , origin Γ x) ∷ Γ) t
    hit (_ , bind′ h k)
  infer s Γ (entry f) with domains (D f) in shape
  ... | [] = miss
  ... | a ∷ as = do
    l ← licensed s f []
    hit (_ , acquire shape l)
  infer s Γ (invoke f xs) = do
    h ← arguments s Γ xs (domains (D f))
    l ← licensed s f (map (origin Γ) xs)
    hit (_ , invoke′ h l)
  infer s Γ (match x bs) = do
    scrutinee ← infer s Γ x
    branches ← rows s Γ (fst scrutinee) (origin Γ x) (width bs) bs miss
    let b , ms , k = branches
    cover ← exhaustive ms
    hit (b , match′ (snd scrutinee) k cover)

  arguments : ∀ s Γ xs as → Choice (Arguments s Γ xs as)
  arguments s Γ [] [] = hit none′
  arguments s Γ (x ∷ xs) (a ∷ as) = do
    h ← expect (infer s Γ x) a
    k ← arguments s Γ xs as
    hit (arg′ h k)
  arguments _ _ _ _ = miss

  -- Synthesize from the arm bodies themselves. The fallback type
  -- closes only an empty suffix. No inhabited type has an empty match.
  rows : ∀ s Γ a g d bs → Choice Ty →
    Choice (Σ Ty λ b → Σ _ (Branches s Γ a g b d bs))
  rows _ _ _ _ _ end miss = miss
  rows _ _ _ _ _ end (hit b) = hit (b , [] , finish)
  rows s Γ a g d (arm p done t bs) _ = do
    Δ , _ , l ← fit d a g p
    b , h ← infer s (Δ ++ Γ) t
    c , _ , k ← rows s Γ a g d bs (hit b)
    refl ← type-equal b c
    hit (b , _ , plain l h k)
  rows s Γ a g d (arm p (check q x gs) t bs) _ = do
    pat ← fit d a g p
    let Δ , _ , l = pat
    b , h ← guards s (Δ ++ Γ) (check q x gs) t
    c , _ , k ← rows s Γ a g d bs (hit b)
    refl ← type-equal b c
    hit (b , _ , guarded l h k)

  guards : ∀ s Γ gs t → Choice (Σ Ty (Conditions s Γ gs t))
  guards s Γ done t = do
    b , h ← infer s Γ t
    hit (b , body′ h)
  guards s Γ (check p x gs) t = do
    a , h ← infer s Γ x
    Δ , _ , l ← fit (depth p) a (origin Γ x) p
    b , k ← guards s (Δ ++ Γ) gs t
    hit (b , test′ h l k)

check-at : ∀ s Γ t b → Choice (Has s Γ t b)
check-at s Γ t = expect (infer s Γ t)

private
  all : ∀ {n} {P : Fin n → Set} → (∀ i → Choice (P i)) → Choice (∀ i → P i)
  all {zero} _ = hit λ ()
  all {suc n} f = do
    p ← f first
    ps ← all (λ i → f (more i))
    hit λ { first → p ; (more i) → ps i }

definitions : Choice Definitions
definitions = all λ f → check-at (hit f) (parameters id (domains (D f)) []) (code (D f)) (result (D f))
