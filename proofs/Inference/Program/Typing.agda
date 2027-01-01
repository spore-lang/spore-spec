{-# OPTIONS --safe --without-K #-}

-- The same judgments are used for an external expression, a recursive
-- body, a subexpression in a callback and a term inside a guard.
open import Foundation
open import Data.Dickson using (Fin)
open import Inference.Program.Syntax
open import Inference.Program.Flow using (Table; module Edges)

module Inference.Program.Typing {m : ℕ} (D : Language.Program (Fin m)) (direct : Table m) where

open Language (Fin m)
open Edges direct
open import Inference.Program.Patterns
open Scope {Fin m}
import Evidence.Matrix as M
open import Evidence.Coverage using (Covers)

Owner = Choice (Fin m)

-- An external caller may freely acquire a checked function. Inside a
-- recursive component it must pay for the call with an actual edge.
License : Owner → Fin m → List Origin → Set
License miss _ _ = ⊤
License (hit f) h g = Edge f h g

private
  variable
    s : Owner
    a b c : Ty
    g : Origin
    Γ Δ : Context
    x y t : Term
    f : Fin m
    p : Pattern
    gs : Tests
    bs : Rows
    d : ℕ

mutual
  data Has (s : Owner) (Γ : Context) : Term → Ty → Set where
    local : ∀ {i} → at i Γ ≡ hit (a , g) → Has s Γ (var i) a
    num : ∀ {i} → Has s Γ (integer i) int
    bit′ : ∀ {b} → Has s Γ (bit b) bool
    single : Has s Γ sole unit
    empty-list : Has s Γ (nil a) (list a)
    tuple′ : Has s Γ x a → Has s Γ y b → Has s Γ (put tuple x y) (product a b)
    item′ : Has s Γ x a → Has s Γ y (list a) → Has s Γ (put item x y) (list a)
    left′ : Has s Γ x a → Has s Γ (inject left b x) (sum a b)
    right′ : Has s Γ x b → Has s Γ (inject right a x) (sum a b)
    leaf′ : ∀ {i} → Has s Γ x a → Has s Γ (grow a i left x) (tree a i)
    fork′ : ∀ {i} → Has s Γ x (i ⇒ tree a i) → Has s Γ (grow a i right x) (tree a i)
    abstract′ : Has s ((a , free) ∷ Γ) t b → Has s Γ (lam a t) (a ⇒ b)
    apply′ : Has s Γ x (a ⇒ b) → Has s Γ y a → Has s Γ (app x y) b
    bind′ : Has s Γ x a → Has s ((a , origin Γ x) ∷ Γ) t b → Has s Γ (let-in x t) b
    acquire : ∀ {as} → domains (D f) ≡ a ∷ as → License s f [] →
      Has s Γ (entry f) (a ⇒ arrows as (result (D f)))
    invoke′ : ∀ {xs} → Arguments s Γ xs (domains (D f)) → License s f (map (origin Γ) xs) →
      Has s Γ (invoke f xs) (result (D f))
    match′ : ∀ {ms} → Has s Γ x a → Branches s Γ a (origin Γ x) b d bs ms →
      Covers M.any ms → Has s Γ (match x bs) b

  data Arguments (s : Owner) (Γ : Context) : List Term → List Ty → Set where
    none′ : Arguments s Γ [] []
    arg′ : ∀ {xs as} → Has s Γ x a → Arguments s Γ xs as → Arguments s Γ (x ∷ xs) (a ∷ as)

  -- A guarded row can be selected but cannot close a coverage gap.
  -- Its failure continuation is typed in the original context Γ.
  data Branches (s : Owner) (Γ : Context) (a : Ty) (g : Origin) (b : Ty) (d : ℕ) :
      Rows → List (Mask d a) → Set where
    finish : Branches s Γ a g b d end []
    plain : ∀ {l ms} → Fits d a g p Δ l → Has s (Δ ++ Γ) t b →
      Branches s Γ a g b d bs ms → Branches s Γ a g b d (arm p done t bs) (l ∷ ms)
    guarded : ∀ {l ms q} → Fits d a g p Δ l → Conditions s (Δ ++ Γ) (check q x gs) t b →
      Branches s Γ a g b d bs ms → Branches s Γ a g b d (arm p (check q x gs) t bs) ms

  data Conditions (s : Owner) (Γ : Context) : Tests → Term → Ty → Set where
    body′ : Has s Γ t b → Conditions s Γ done t b
    test′ : ∀ {l} → Has s Γ x a → Fits d a (origin Γ x) p Δ l →
      Conditions s (Δ ++ Γ) gs t b → Conditions s Γ (check p x gs) t b

-- Inverting the application recovers the type of the captured local.
-- Use the same inversion for syntactic and semantic preservation.
captured : ∀ {i} → Has s ((a , free) ∷ Γ) (app (var (suc i)) (var 0)) b →
  Σ Origin λ g → at i Γ ≡ hit ((a ⇒ b) , g)
captured (apply′ (local p) (local refl)) = _ , p

DefinitionOK : Fin m → Set
DefinitionOK f = Has (hit f) (parameters id (domains (D f)) []) (code (D f)) (result (D f))

Definitions = ∀ f → DefinitionOK f
