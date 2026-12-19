{-# OPTIONS --safe --without-K --two-level #-}

module Arithmetic.Kernel where

open import Syntax
open import Model using (Env; sound; substitute; computation)
open import Foundation using (_≡_; ¬_; ⊤; tt; _⊎_; inl; inr; _,_; ⊥; true)
import Foundation as F
import Task.Tree as T
import Arithmetic.Integer as I
import Arithmetic.Euclidean as D
import Arithmetic.Primitive as P

Divisor : Ty Γ lzero
Divisor = Σ Int (When (nonzero (cast (sub-Int wk) top)))

checked : (op : P.Part) (x : Tm Γ Int) → Tm Γ Divisor → Tm Γ Int
checked op x d = divmod op x (fst d) (cast valid (snd d))
  where
  valid : When (nonzero (cast (sub-Int wk) top)) [ single (fst d) ] ≈ When (nonzero (fst d))
  valid = chain (sub-When (single (fst d)) _) (when-cong (β-test (fst d)))

-- The same proof works for any realization of any open context. A
-- substitution, a function call or a handler may supply that environment.
safe : (y : Tm Γ Int) → Tm Γ (When (nonzero y)) →
       (σ : Sub Δ Γ) (ρ : Env Δ) → D.Nonzero (sound (y ⟨ σ ⟩) ρ)
safe y p σ ρ = D.certify (P.truth (sound (p ⟨ σ ⟩) ρ))

no-zero : Tm Γ (When (nonzero (integer (I.pos 0)))) → Env Γ → ⊥
no-zero h ρ = safe (integer (I.pos 0)) h ident ρ F.refl

reduction-under : {x y : Tm Γ A} → x ≃ y → (σ : Sub Δ Γ) (ρ : Env Δ) →
                  sound (x ⟨ σ ⟩) ρ ≡ sound (y ⟨ σ ⟩) ρ
reduction-under e σ ρ = F.cong (λ f → f ρ) (computation (reindex e σ))

closed-divmod : (op : P.Part) (x y : I.ℤ) (p : P.When (D.is-nonzero y)) →
  sound {Γ = ε}
    (divmod op (integer x) (integer y) (cast (rev (when-literal y)) (literal p))) tt
  ≡ P.compute op x y p
closed-divmod op x y p = reduction-under (β-divmod {Γ = ε} op x y p) ident tt

-- The erased primitive has a genuine failure alternative. Prove it is
-- unreachable without assuming a run-time proof of nonzero.
Input : Set
Input = F.Σ I.ℤ (λ y → P.When (D.is-nonzero y))

Outcome : Set
Outcome = ⊤ ⊎ I.ℤ

compact : P.Part → I.ℤ → I.ℤ → Outcome
compact op x (I.pos F.zero) = inl tt
compact op x (I.pos (F.suc n)) = inr (P.compute op x (I.pos (F.suc n)) tt)
compact op x (I.neg n) = inr (P.compute op x (I.neg n) tt)

no-failure : (op : P.Part) (x y : I.ℤ) (p : P.When (D.is-nonzero y)) →
             inr (P.compute op x y p) ≡ compact op x y
no-failure op x (I.pos F.zero) ()
no-failure op x (I.pos (F.suc n)) tt = F.refl
no-failure op x (I.neg n) tt = F.refl

full : {S : T.Signature} → P.Part → T.Tree S I.ℤ → T.Tree S Input → T.Tree S Outcome
full op a b = a T.>>= λ x → b T.>>= λ { (y , p) → T.done (inr (P.compute op x y p)) }

erased : {S : T.Signature} → P.Part → T.Tree S I.ℤ → T.Tree S I.ℤ → T.Tree S Outcome
erased op a b = a T.>>= λ x → b T.>>= λ y → T.done (compact op x y)

drop : {S : T.Signature} → T.Tree S Input → T.Tree S I.ℤ
drop b = b T.>>= λ d → T.done (F.fst d)

erasure : {S : T.Signature} (op : P.Part) (a : T.Tree S I.ℤ) (b : T.Tree S Input) →
          full op a b T.≈ erased op a (drop b)
erasure op (T.ask c k) b = T.step c λ r → erasure op (k r) b
erasure op (T.done x) (T.ask c k) = T.step c λ r → erasure op (T.done x) (k r)
erasure op (T.done x) (T.done (y , p)) = T.result (no-failure op x y p)

after-bind : {S : T.Signature} {B : Set i} (k : Outcome → T.Tree S B)
             (op : P.Part) (a : T.Tree S I.ℤ) (b : T.Tree S Input) →
  (full op a b T.>>= k) T.≈ (erased op a (drop b) T.>>= k)
after-bind k op a b = T.congruent k k (erasure op a b) (λ v → T.same (k v))
