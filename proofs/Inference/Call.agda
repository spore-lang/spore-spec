{-# OPTIONS --safe --without-K #-}

-- Ordinary pure calls after resolving the callee. Type and value
-- parameters share a telescope. Classifiers are determined by the
-- environment, never supplied as annotations on individual actuals.
open import Foundation
open import Cartesian.Decision using (Decide; decided; and?)

module Inference.Call {Name : Set} (names : Decide Name) where

open import Inference.Matching names public
open import Evidence.Decision using (Subsingleton; unique)

record Declaration : Set where
  constructor fn
  field
    implicit slots : List Pattern
    result : Pattern
open Declaration public

record Arguments : Set where
  constructor args
  field
    written : List (Choice Code)
    actuals : List Code
open Arguments public

-- The entire group may be omitted. Within a written group miss is
-- the '_' at its own position. Check the arity before using any hint.
module In (infer : Code → Choice Code) where
  private
    written-at : ℕ → List Pattern → List (Choice Code) → List Equation
    written-at _ [] [] = []
    written-at i (p ∷ ps) (miss ∷ vs) = written-at (suc i) ps vs
    written-at i (p ∷ ps) (hit v ∷ vs) with infer v
    ... | miss = invalid ∷ []
    ... | hit t = match (meta i) [] v ∷ match p [] t ∷ written-at (suc i) ps vs
    written-at _ _ _ = invalid ∷ []

    supplied : List Pattern → List (Choice Code) → List Equation
    supplied ps [] = []
    supplied ps vs@(_ ∷ _) = written-at 0 ps vs

  -- For slot i the classifier may use *only* the preceding actual
  -- terms. The first-order fragment admits independently synthesizable
  -- operands, so their terms are unchanged by conversion.
  operands : List Code → List Pattern → List Code → List Equation
  operands xs [] [] = []
  operands xs (p ∷ ps) (x ∷ ys) with infer x
  ... | miss = invalid ∷ []
  ... | hit t = match p xs t ∷ operands (xs ++ (x ∷ [])) ps ys
  operands _ _ _ = invalid ∷ []

  -- Recheck inferred inputs, including inferred *values*, under their
  -- own implicit prefix. This rejects e.g. [A : Type, x : A] with
  -- solutions A = Int and x = true, even if the constraint is unique.
  Inputs : List Code → List Pattern → List Code → Set
  Inputs us [] [] = ⊤
  Inputs us (p ∷ ps) (v ∷ vs) = Witness (infer v) ×
    (inst us [] p ≡ infer v) × Inputs (us ++ (v ∷ [])) ps vs
  Inputs _ _ _ = ⊥

  private
    known? : (t : Choice Code) → Dec (Witness t)
    known? miss = no id
    known? (hit _) = yes tt

    inputs? : ∀ us ps vs → Dec (Inputs us ps vs)
    inputs? us [] [] = yes tt
    inputs? us (p ∷ ps) (v ∷ vs) = and? (known? (infer v))
      (and? (choice codes (inst us [] p) (infer v)) (inputs? (us ++ (v ∷ [])) ps vs))
    inputs? _ [] (_ ∷ _) = no id
    inputs? _ (_ ∷ _) [] = no id

    same-inputs : ∀ us ps vs → Subsingleton (Inputs us ps vs)
    same-inputs _ [] [] _ _ = refl
    same-inputs us (p ∷ ps) (v ∷ vs) (h , e , s) (k , d , t) =
      cong₂ _,_ (unique (infer v) h k)
        (cong₂ _,_ (decided (choice codes) e d) (same-inputs (us ++ (v ∷ [])) ps vs s t))
    same-inputs _ [] (_ ∷ _) ()
    same-inputs _ (_ ∷ _) [] ()

  module Apply (f : Declaration) (a : Arguments) (want : Choice Code) where
    private
      hint : Choice Code → List Equation
      hint miss = []
      hint (hit t) = match (result f) (actuals a) t ∷ []

    constraints = supplied (implicit f) (written a) ++ hint want ++ operands [] (slots f) (actuals a)
    module P = Problem (length (implicit f)) constraints

    Returns : List Code → Choice Code
    Returns us = inst us (actuals a) (result f)

    Typed : List Code → Set
    Typed us = P.Valid us × Inputs [] (implicit f) us × Witness (Returns us)
    Derivation = Σ (List Code) Typed

    private
      same : ∀ us → Subsingleton (Typed us)
      same us (p , q , h) (p′ , q′ , h′) = cong₂ _,_ (P.coherent us p p′)
        (cong₂ _,_ (same-inputs [] (implicit f) us q q′) (unique (Returns us) h h′))

    coherent : Subsingleton Derivation
    coherent (us , d) (vs , e) with P.principal (fst d) (fst e)
    ... | refl = cong (us ,_) (same us d e)

    check : Dec Derivation
    check with P.solve
    ... | no bad = no λ { (us , v , _) → bad (us , v) }
    ... | yes (us , valid) with and? (inputs? [] (implicit f) us) (known? (Returns us))
    ...   | yes d = yes (us , valid , d)
    ...   | no bad = no λ { (vs , v , d) →
      bad (subst (λ xs → Inputs [] (implicit f) xs × Witness (Returns xs)) (P.principal v valid) d) }

    output : Derivation → Code
    output (us , _ , _ , h) = extract (Returns us) h

    -- Recover the instantiated domains independently of the result
    -- check. This is also what a checker emitting the final call needs.
    private
      skip : ∀ us qs rs → Fits us (qs ++ rs) → Fits us rs
      skip us [] rs d = d
      skip us (invalid ∷ _) _ ()
      skip us (match _ _ _ ∷ qs) rs (_ , d) = skip us qs rs d

    body : ∀ {us} → Typed us → Fits us (hint want ++ operands [] (slots f) (actuals a))
    body {us} d = skip us (supplied (implicit f) (written a)) _ (snd (snd (fst d)))

    arguments : ∀ {us} → Typed us → Fits us (operands [] (slots f) (actuals a))
    arguments {us} d = skip us (hint want) _ (body d)

  checked-result : ∀ f a t {us} → Apply.Typed f a (hit t) us →
    inst us (actuals a) (result f) ≡ hit t
  checked-result f a t d = fst (Apply.body f a (hit t) d)
