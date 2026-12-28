{-# OPTIONS --safe --without-K --two-level #-}

-- The pure core has unary application. A fully applied call with a
-- single implicit type argument and no value arguments supplies just
-- the type code. The empty value-argument list contributes no term.
module Cartesian.ListCall where

open import Foundation using (_≡_; refl; cong; subst) renaming (List to Values)
open import Syntax
open import Model using (Env; interpret; sound; computation)
open import Cartesian.ImplicitLists using (Rhs; brackets; omitted; explicit)

parameter : Ty (Γ ▻ U i) i
parameter = El (cast (sub-U wk) top)

empty : Tm Γ (Π (U i) (List parameter))
empty = lam nil

instantiate : (A : Ty Γ i) → parameter [ single (code A) ] ≈ A
instantiate A = chain (lookup (code A)) decode

call : (A : Ty Γ i) → Tm Γ (List A)
call A = cast (List-cong (instantiate A)) (cast (sub-List _) (app empty (code A)))

-- Beta leaves a substitution on the body. Push it through nil,
-- then convert the element type. Every step is a core derivation.
reduces : (A : Ty Γ i) → call A ≃ nil
reduces A = then-eq (cast-cong (List-cong (instantiate A))
  (then-eq (cast-cong (sub-List _) (β-app nil (code A))) (sub-nil _)))
  (cast-nil (instantiate A))

private
  variable
    Name Label : Set

-- Both calling conventions use the argument from the derivation.
-- Only a literal skips the definition and its application.
term : Rhs Name Label → (A : Ty Γ i) → Tm Γ (List A)
term brackets A = nil
term (omitted _) A = call A
term (explicit _ _) A = call A

normalize : (e : Rhs Name Label) (A : Ty Γ i) → term e A ≃ nil
normalize brackets A = equal
normalize (omitted _) A = reduces A
normalize (explicit _ _) A = reduces A

computes : (e : Rhs Name Label) (A : Ty Γ i) → sound (term e A) ≡ sound (nil {A = A})
computes e A = computation (normalize e A)

-- The index comparison is an equality of labels. The carriers
-- themselves need neither decidable equality nor uniqueness of paths.
agree : (types : Label → Ty Γ i) (ρ : Env Γ) (e f : Rhs Name Label)
  {a b : Label} (p : a ≡ b) →
  subst (λ t → Values (interpret (types t) ρ)) p (sound (term e (types a)) ρ) ≡
    sound (term f (types b)) ρ
agree types ρ e f {a} refl = cong (λ g → g ρ)
  (computation (then-eq (normalize e (types a)) (reverse (normalize f (types a)))))
