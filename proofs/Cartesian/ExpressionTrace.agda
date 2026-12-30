{-# OPTIONS --safe --without-K --two-level #-}

-- Recover a derivation by following a path in the observed core,
-- rather than searching for a call with a matching normal result.
module Cartesian.ExpressionTrace where

open import Cartesian.CallReplay hiding (Trace; trace)
open import Evidence.Decision using (nat?)
open import Inference.Telescope nat? using (reverse-onto)
import Inference.Decoration as D
import Inference.Conversion as C
open C using (Term; _·_; delta)

-- Every application has its own declaration, actuals, contextual
-- hint and solution. The ambient classifier stays fixed on descent.
record Entry (ν : Types) (c : Call) (b : Program) (t : Term) (xs : List Term) : Set where
  constructor entry
  src = b
  field
    args₀ : Arguments
    want : Choice Code
    derivation : In.Apply.Derivation ν (signature src) args₀ want
    agrees : Read.call ν (callee c) src args₀ want derivation ≡ c
    result-type : C.normal t ≡ hit (specialized c)
    slots : ∀ i → C.select i (reverse-onto xs []) ≡ lookup i (inputs c ++ operands c)
    result-value : Code
    readback : reduced c ≡ hit result-value
    classified : ν result-value ≡ hit (specialized c)
    computes : C.normal (delta c b t xs) ≡ hit result-value

  converts : C._≈_ (delta c b t xs) (C.embed result-value)
  converts = C.reduces (delta c b t xs) computes

private
  variable
    ν : Types
    c : Call
    b : Program
    t x y : Term
    xs : List Term

-- Stack index 0 is the last ordinary argument, or the last implicit
-- argument when the ordinary group is empty. Repeated entries keep
-- distinct indices. A path may also enter a dependent result type.
data Occurs (z : Term) : Term → Set where
  hereᵀ : Occurs z z
  leftᵀ : Occurs z x → Occurs z (x · y)
  rightᵀ : Occurs z y → Occurs z (x · y)
  typeᵀ : Occurs z t → Occurs z (delta c b t xs)
  slotᵀ : ∀ i → lookup i xs ≡ hit x → Occurs z x → Occurs z (delta c b t xs)

All : Types → Term → Set
All ν = D.All {Entry ν}

private
  select : ∀ {ν} i xs → D.Every {Entry ν} xs → lookup i xs ≡ hit x → All ν x
  select _ [] _ ()
  select {ν = ν} zero (_ ∷ _) (p , _) e = subst (All ν) (inj e) p
  select (suc i) (_ ∷ xs) (_ , ps) e = select i xs ps e

descend : Occurs x y → All ν y → All ν x
descend hereᵀ p = p
descend (leftᵀ h) (p , _) = descend h p
descend (rightᵀ h) (_ , q) = descend h q
descend (typeᵀ h) (_ , p , _) = descend h p
descend (slotᵀ i e h) (_ , _ , ps) = descend h (select i _ ps e)

recover : Occurs (delta c b t xs) y → All ν y → Entry ν c b t xs
recover h p = fst (descend h p)

-- The roots are the observed result, type and optional hint (or the
-- sequence of live wall terms). Obtain a node without being given a
-- derivation, its source arguments or a candidate solution.
record Trace (ν : Types) (roots : List Term) : Set where
  constructor trace
  field
    every : D.Every {Entry ν} roots

  root : ∀ i {x} → lookup i roots ≡ hit x → All ν x
  root i = select i roots every

  at-call : ∀ i {x c b t xs} → lookup i roots ≡ hit x →
    Occurs (delta c b t xs) x → Entry ν c b t xs
  at-call i h path = recover path (root i h)

-- Every subtree normalizes, including a subterm the parent discards.
-- Thus conversion can be decided at *any pair of observed positions*,
-- without a fuel hypothesis, a guessed type or an observer's result.
total : ∀ {ν} (x : Term) → All ν x → Σ Code λ t → C.normal x ≡ hit t
total (C.name i) _ = ref i , refl
total (f · x) (p , q) =
  let a , h = total f p
      b , k = total x q
  in (a ∙ b) , cong₂ _⊛_ h k
total (delta c b t xs) (e , _) = Entry.result-value e , Entry.computes e

compare : ∀ {ν x y} → All ν x → All ν y → Dec (C._≈_ x y)
compare {ν} {x} {y} p q =
  C.Compare.decide {x} {y} (snd (total x p)) (snd (total y q))
