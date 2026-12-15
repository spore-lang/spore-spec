{-# OPTIONS --safe --without-K --two-level #-}

module Arithmetic.Kernel where

open import Syntax
open import Model using (Env; sound; evaluate; substitute; computation)
open import Foundation using (_≡_; ¬_; ⊤; tt; _⊎_; inl; inr; _,_; ⊥; true)
import Foundation as F
import Effects.Tree as E
import Effects.Handler as H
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
  E.run (evaluate {Γ = ε} (return
    (divmod op (integer x) (integer y) (cast (rev (when-literal y)) (literal p)))) tt)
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

full : P.Part → E.Tree S I.ℤ → E.Tree S Input → E.Tree S Outcome
full op a b = a E.>>= λ x → b E.>>= λ { (y , p) → E.done (inr (P.compute op x y p)) }

erased : P.Part → E.Tree S I.ℤ → E.Tree S I.ℤ → E.Tree S Outcome
erased op a b = a E.>>= λ x → b E.>>= λ y → E.done (compact op x y)

drop : E.Tree S Input → E.Tree S I.ℤ
drop b = b E.>>= λ d → E.done (F.fst d)

erasure : (op : P.Part) (a : E.Tree S I.ℤ) (b : E.Tree S Input) →
          full op a b E.≈ erased op a (drop b)
erasure op (E.ask c k) b = E.step c λ r → erasure op (k r) b
erasure op (E.done x) (E.ask c k) = E.step c λ r → erasure op (E.done x) (k r)
erasure op (E.done x) (E.done (y , p)) = E.result (no-failure op x y p)

after-handler : {B : Set i} (ret : Outcome → E.Tree T B) (arms : H.Arms S T B)
                (op : P.Part) (a : Program Γ (S E.⊕ T) Int)
                (b : Program Γ (S E.⊕ T) Divisor) (ρ : Env Γ) →
  H.handle ret arms (full op (evaluate a ρ) (evaluate b ρ)) E.≈
  H.handle ret arms (erased op (evaluate a ρ) (drop (evaluate b ρ)))
after-handler ret arms op a b ρ = H.handle-cong ret arms (erasure op (evaluate a ρ) (evaluate b ρ))
