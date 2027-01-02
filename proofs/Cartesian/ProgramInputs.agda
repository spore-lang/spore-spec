{-# OPTIONS --safe --without-K --two-level #-}

-- A kernel caller supplies related machine inputs. Recovering an
-- arbitrary machine closure as a kernel function is not required.
module Cartesian.ProgramInputs where

open import Agda.Primitive using (SSetω)
open import Foundation
open import Data.Dickson using (Fin)
import Data.Induction as W
open import Inference.Program.Syntax
open import Inference.Program.Patterns using (free)
open import Cartesian.ProgramData
import Inference.Program.Binary as Binary
import Inference.Program.Rank as R
import Syntax as K
import Model as M

record Supply {m : ℕ} (D : Language.Program (Fin m)) (ts : List Ty) : SSetω where
  constructor supply
  open Language (Fin m)
  field
    scope : K.Ctx lzero
    send : M.Env scope → Σ Env (λ ρ → R.Envs D (R.base D) (map (λ a → a , free) ts) ρ ρ)

private
  variable
    m : ℕ
    D : Language.Program (Fin m)
    ts : List Ty
    a : Ty

ordinary : ⦃ I : Inputs ts ⦄ → Supply D ts
ordinary {D = D} ⦃ I ⦄ = supply (context I) (Caller.arguments D I)

-- The label either carries a leaf or asks for a Boolean-indexed pair
-- of children. No equality of the child functions is used here.
module BinaryInput {m : ℕ} (D : Language.Program (Fin m)) {a} (A : Layout a) where
  open Language (Fin m)
  open R D using (Related; tip)
  open Values {m} K.ε
  open Binary D using (paired; node)

  Label = M.interpret (ty A) tt ⊎ ⊤
  Arity : Label → Set
  Arity (inl _) = ⊥
  Arity (inr _) = Bool

  source : ∀ {Δ : K.Ctx lzero} → K.Ty Δ lzero
  source = K.W (K.payload Label) (K.field-type Arity (K.cast (K.sub-payload K.wk) K.top))

  send : W.W Label Arity → Σ Value λ v → Related (tree a bool) v v
  send (W.sup (inl x) _) = wrap left (encode A tt x) , tip (Checked.assigned D A tt x)
  send (W.sup (inr _) f) =
    let l , p = send (f true)
        r , q = send (f false)
    in node l r , paired {a = a} p q

binary : ⦃ A : Layout a ⦄ → Supply D ts → Supply D (tree a bool ∷ ts)
binary {D = D} ⦃ A ⦄ tail = supply (K._▻_ scope B.source) λ where
    (γ , x) → let ρ , h = send γ
                  v , p = B.send x
              in (v ∷ ρ) , R.extend p tt h
  where
  open Supply tail
  module B = BinaryInput D A

prepend : ⦃ A : Layout a ⦄ → Supply D ts → Supply D (a ∷ ts)
prepend {a = a} {D = D} ⦃ A ⦄ tail = supply (K._▻_ scope (ty A)) λ where
    (γ , x) → let ρ , h = send γ
              in (encode A γ x ∷ ρ) , R.extend (Checked.assigned D A γ x) tt h
  where
  open Supply tail
  open Values {_} scope
