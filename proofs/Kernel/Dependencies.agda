{-# OPTIONS --safe --without-K #-}

module Kernel.Dependencies where

open import Foundation
open import Kernel.Certificate
open import Arithmetic.Primitive using () renaming (intro to holds)

private
  variable
    A B : Claim
    Γ Ψ Δ Ω : List Claim
    n : ℕ

-- Keep the actual slot. Two axioms may have extensionally identical
-- signatures and still constitute different assumptions.
Use : List Claim → Set
Use Δ = Σ ℕ λ n → Σ Claim λ A → Index A n Δ

uses : Derivation Δ Γ A → List (Use Δ)
uses (var i) = []
uses (trust i) = (_ , _ , i) ∷ []
uses reflᶻ = []
uses (true-nz p) = []
uses (fstᵈ d) = uses d
uses (sndᵈ d) = uses d
uses (pack d e) = uses d ++ uses e
uses (chain d e) = uses d ++ uses e
uses (lam d) = uses d
uses (app d e) = uses d ++ uses e

Env : List Claim → Set
Env [] = ⊤
Env (A ∷ Γ) = Valid A × Env Γ

fetch : Index A n Γ → Env Γ → Valid A
fetch this = fst
fetch (next i) = fetch i ∘ snd

Given : List (Use Δ) → Set
Given [] = ⊤
Given ((_ , A , _) ∷ xs) = Valid A × Given xs

private
  variable
    xs ys : List (Use Δ)

restrict : (xs : List (Use Δ)) → Given (xs ++ ys) → Given xs × Given ys
restrict [] p = tt , p
restrict (_ ∷ xs) (v , p) with restrict xs p
... | l , r = (v , l) , r

-- No hypothesis about the validity of unreferenced axioms.
sound : (d : Derivation Δ Γ A) → Env Γ → Given (uses d) → Valid A
sound (var i) ρ _ = fetch i ρ
sound (trust i) _ (v , _) = v
sound reflᶻ _ _ = refl
sound (true-nz p) _ _ = holds p
sound (fstᵈ d) ρ p = fst (sound d ρ p)
sound (sndᵈ d) ρ p = snd (sound d ρ p)
sound (pack d e) ρ p with restrict (uses d) p
... | l , r = sound d ρ l , sound e ρ r
sound (chain d e) ρ p with restrict (uses d) p
... | l , r = trans (sound d ρ l) (sound e ρ r)
sound (lam d) ρ p x = sound d (x , ρ) p
sound (app d e) ρ p with restrict (uses d) p
... | l , r = sound d ρ l (sound e ρ r)

-- Linking substitutes checked bodies even under open function scopes.
-- The resulting certificate is independently audited for its remaining
-- imports. An imported signature alone never discharges an obligation.
Scope : List Claim → List Claim → Set
Scope Γ Ψ = ∀ {n A} → Index A n Γ → Σ ℕ λ m → Index A m Ψ

lift : Scope Γ Ψ → Scope (A ∷ Γ) (A ∷ Ψ)
lift f this = 0 , this
lift f (next i) with f i
... | m , j = suc m , next j

rename : Scope Γ Ψ → Derivation Δ Γ A → Derivation Δ Ψ A
rename f (var i) = var (snd (f i))
rename f (trust i) = trust i
rename f reflᶻ = reflᶻ
rename f (true-nz p) = true-nz p
rename f (fstᵈ d) = fstᵈ (rename f d)
rename f (sndᵈ d) = sndᵈ (rename f d)
rename f (pack d e) = pack (rename f d) (rename f e)
rename f (chain d e) = chain (rename f d) (rename f e)
rename f (lam d) = lam (rename (lift f) d)
rename f (app d e) = app (rename f d) (rename f e)

Definitions : List Claim → List Claim → Set
Definitions Δ Ω = ∀ {A n} → Index A n Δ → Derivation Ω [] A

link : Definitions Δ Ω → Derivation Δ Γ A → Derivation Ω Γ A
link f (var i) = var i
link f (trust i) = rename (λ ()) (f i)
link f reflᶻ = reflᶻ
link f (true-nz p) = true-nz p
link f (fstᵈ d) = fstᵈ (link f d)
link f (sndᵈ d) = sndᵈ (link f d)
link f (pack d e) = pack (link f d) (link f e)
link f (chain d e) = chain (link f d) (link f e)
link f (lam d) = lam (link f d)
link f (app d e) = app (link f d) (link f e)

closed : (d : Derivation Δ Γ A) → uses d ≡ [] → Env Γ → Valid A
closed d p ρ = sound d ρ (subst Given (sym p) tt)

after-link : (f : Definitions Δ Ω) (d : Derivation Δ Γ A) →
             uses (link f d) ≡ [] → Env Γ → Valid A
after-link f d = closed (link f d)
