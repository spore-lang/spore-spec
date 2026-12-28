{-# OPTIONS --safe --without-K --two-level #-}

-- One resolved, pure call, with a fresh solution at every live clause.
-- No implicit vector comes from the expected-type path or the observer.
open import Foundation
open import Cartesian.Decision using (Decide)
open import Cartesian.Faces using (Face; Dim; Holds; bound; _+ᵈ_; _·_)

module Cartesian.CallClauses {Name : Set} (names : Decide Name) where

open import Inference.Call names public
import Cartesian.FibreCheck as Fibre
open import Evidence.Decision using (accepted)

private
  variable
    X V W : Set

-- Supplying every meta occurring in the result removes the result
-- hint in synthesis mode. In checking mode the result is always tested.
closed : List (Choice Code) → Pattern → Bool
closed vs (meta i) = accepted (then-match (lookup i vs) id)
closed vs (a ∗ b) with closed vs a
... | true = closed vs b
... | false = false
closed _ _ = true

module For {P} (dp : Decide P) (endpoints : P → Bool → Code)
    (infer : Code → Choice Code) (f : Declaration) (a : Arguments) where
  open Fibre codes dp endpoints public using (Expected; atom; neutral; project; sub; module Local)
  module A = In.Apply infer f a

  open Local id id (λ t → yes (t , refl))
      (λ t → A.Derivation (hit t)) (λ t → A.coherent (hit t)) (λ t → A.check (hit t))
      public using (Checks; coherent; check; convert; restrict; module Cases)

  private
    hint : Bool → Expected X → Choice Code
    hint false (atom t) = hit t
    hint _ _ = miss

    advice : Expected X → Choice Code
    advice = hint (closed (written a) (result f))

  open Cases (λ n → A.Derivation (advice n)) (λ n → A.check (advice n)) public
  inputs : {n : Expected X} → Checks n → List Code
  inputs (_ , (us , _) , _) = us

  -- The specialized type is recomputed from the actual operands and
  -- all inferred parameters. It agrees at the exact boundary index.
  typed : ∀ {n : Expected X} (d : Checks n) →
    inst (inputs d) (actuals a) (result f) ≡ hit (fst d)
  typed (t , (_ , h) , _) = In.checked-result infer f a t h

  module Wall {I Δ} (di : Decide I) (n : Expected (I +ᵈ Δ)) (φ : Face I) where
    module C = Check di n
    open C.Run φ public renaming (result to verdict)
    module Given (ok : Pass verdict) where
      rows = fst (accept verdict ok)
      open C.Given φ rows public
      inferred : ∀ (α : C.Xs → Dim V) (β : V → Dim W) h k →
        inputs (derive α h) ≡ inputs (derive (β · α) k)
      inferred α β h k = cong inputs (stable α β h k)
