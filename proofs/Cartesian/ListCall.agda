{-# OPTIONS --safe --without-K --two-level #-}

-- The pure core has unary application. A fully applied call with a
-- single implicit type argument and no value arguments supplies just
-- the type code. The empty value-argument list contributes no term.
module Cartesian.ListCall where

open import Foundation using (_≡_; refl; cong; subst) renaming (List to Values)
open import Syntax
import Kernel.Spine as Spine
open Spine using (parameter; type-arg; instantiates)
open import Model using (Env; interpret; sound; computation)
open import Cartesian.ImplicitLists using (Rhs; brackets; omitted; explicit)

empty : Tm Γ (Π (U i) (List parameter))
empty = lam nil

module Empty {g i} {Γ : Ctx g} (A : Ty Γ i) where
  σ = extend ident (type-arg ident A)
  spine : Spine.Spine ident empty (nil {A = parameter} ⟨ σ ⟩)
  spine = Spine.more (type-arg ident A) Spine.done

  call : Tm Γ (List A)
  call = cast (List-cong (instantiates ident A)) (cast (sub-List σ) (Spine.call spine))

  reduces : call ≃ nil
  reduces = then-eq (cast-cong (List-cong (instantiates ident A))
    (then-eq (cast-cong (sub-List σ) (Spine.beta spine)) (sub-nil σ)))
    (cast-nil (instantiates ident A))
open Empty public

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
