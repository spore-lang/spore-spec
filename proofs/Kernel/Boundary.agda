{-# OPTIONS --safe --without-K --two-level #-}

module Kernel.Boundary where

open import Foundation
open import Kernel.Certificate
open import Kernel.Dependencies
open import Evidence.Decision using (Choice; hit; miss)
open import Arithmetic.Integer using (ℤ; pos; neg)
open import Arithmetic.Primitive using (Part; compute)
open import Arithmetic.Kernel using (compact; no-failure)
open import Effects.Tree using (Tree; Signature; done; _>>=_; _≈_; result; step; ask)

private
  variable
    A : Claim
    Γ Δ : List Claim

data Demand : Set where
  logical safety runtime : Demand

Permitted : Demand → List (Use Δ) → Set
Permitted logical _ = ⊤
Permitted safety xs = xs ≡ []
Permitted runtime xs = xs ≡ []

permit : (k : Demand) (xs : List (Use Δ)) → Choice (Permitted k xs)
permit logical xs = hit tt
permit safety [] = hit refl
permit safety (_ ∷ _) = miss
permit runtime [] = hit refl
permit runtime (_ ∷ _) = miss

Checked : Demand → List Claim → List Claim → Claim → Set
Checked k Δ Γ A = Σ (Derivation Δ Γ A) λ d → Permitted k (uses d)

verify : (k : Demand) (Δ Γ : List Claim) (A : Claim) → Raw → Choice (Checked k Δ Γ A)
verify k Δ Γ A t with check Δ Γ A t
... | miss = miss
... | hit d with permit k (uses d)
...   | miss = miss
...   | hit p = hit (d , p)

-- A safety premise may occupy no storage but it is still audited.
guarantee : Checked safety Δ Γ A → Env Γ → Valid A
guarantee (d , p) = closed d p

zero-refuted : Checked safety Δ Γ (nz (pos 0)) → Env Γ → ⊥
zero-refuted d ρ = guarantee d ρ

-- Substitution includes the response from a suspended handler. Under
-- every permitted response the erased primitive returns the same result.
module Resume (S : Signature) (Δ Γ : List Claim) (op : Part) (x y : ℤ)
              (cert : Checked safety Δ Γ (nz y)) where
  safe-tail : (t : Tree S (Env Γ)) →
    (t >>= λ ρ → done (inr (compute op x y (guarantee cert ρ)))) ≈
    (t >>= λ _ → done (compact op x y))
  safe-tail (done ρ) = result (no-failure op x y (guarantee cert ρ))
  safe-tail (ask c k) = step c λ r → safe-tail (k r)

-- Executable negative tests. Missing fields, unmatched endpoints,
-- a hole in an unused component and an invalid local reference fail
-- even when the caller promises to erase the whole proof.
private
  Z = pos 0
  O = pos 1
  bad = nz Z
  imports = bad ∷ []

wrong : verify logical [] [] (eq Z O) (reflexive Z) ≡ miss
wrong = refl

wrong-middle : infer [] [] (compose (reflexive Z) (reflexive O)) ≡ miss
wrong-middle = refl

missing : verify logical imports [] bad (member 1) ≡ miss
missing = refl

unresolved : verify logical [] [] (nz O) (first (pair (nonzero O) hole)) ≡ miss
unresolved = refl

out-of-scope : infer imports [] (intro bad (local 1)) ≡ miss
out-of-scope = refl

unrelated : verify logical imports [] bad (member 0) ≡ hit (trust this , tt)
unrelated = refl

indirect : Raw
indirect = apply (intro bad (local 0)) (member 0)

transitive : verify safety imports [] bad indirect ≡ miss
transitive = refl

captured : verify runtime imports [] (nz O ⇒ bad) (intro (nz O) (member 0)) ≡ miss
captured = refl

-- An actual definition can replace the import, even under a lambda.
one : Definitions (nz O ∷ []) []
one this = true-nz refl

delegate : Derivation (nz O ∷ []) [] (bad ⇒ nz O)
delegate = lam (trust this)

linked : uses (link one delegate) ≡ []
linked = refl

realized : Valid (bad ⇒ nz O)
realized = after-link one delegate linked tt
