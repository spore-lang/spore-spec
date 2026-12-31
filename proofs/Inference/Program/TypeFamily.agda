{-# OPTIONS --safe --without-K #-}

-- A transparent family is itself a checked source definition. Its
-- exported constants all inhabit Type@<0>. A type selected by a row
-- may instead be a field of the matched constructor.
open import Inference.Program.Syntax

module Inference.Program.TypeFamily {Name : Set} (D : Language.Program Name) where

open import Foundation
open Language Name hiding (body; result)
open import Inference.Program.Motive D
open import Inference.Program.Machine D using (run; _▷_)
open import Inference.Program.Elimination D using (Selection; select-body)
import Inference.Program.Clauses D as C
open import Evidence.Decision using (Witness; extract)

private
  declare : T.Pattern → T.Declaration
  declare _ = T.fn [] [] (abstract-name 0)

  size : ∀ cs → length (map declare cs) ≡ length cs
  size [] = refl
  size (_ ∷ cs) = cong suc (size cs)

  unique : ∀ fuel {s t} (e : s ≡ t) {l : Selection s} {r : Selection t} →
    select-body fuel s ≡ hit l → select-body fuel t ≡ hit r → subst Selection e l ≡ r
  unique fuel refl p q = T.inj (trans (sym p) q)

classify : List T.Pattern → Term → Source
classify cs t = source (map declare cs) (direct (abstract-name 0)) t

module AtConstructor (fuel : ℕ) (cs : List T.Pattern) (t : Term) (c : Constructor) where
  module Formation = Review fuel (classify cs t) c
  module Evaluation = Compute fuel c cs t

  -- The type and value passes make the very same selection. In
  -- particular they cannot agree merely because both branches happen
  -- to return the same type.
  same-input : Formation.start ≡ Evaluation.start
  same-input = cong (λ n → run t (Constructor.environment c n) ▷ []) (size cs)

  same-branch : (s : Formation.Site) (r : Evaluation.Reduction) →
    subst Selection same-input (Formation.Site.branch s) ≡ Evaluation.Reduction.branch r
  same-branch s r = unique fuel same-input (Formation.Site.picked s) (Evaluation.Reduction.picked r)

-- Specialize the next domain using the already tested tag. When the
-- result expression is F(p.0), compute it independently on the actual
-- projection of the whole constructor. Only the clauses are shared.
module Discriminate (fuel : ℕ) (cs : List T.Pattern) (rs : Rows) (shape : C.Binary) where
  definition = match (var 0) rs
  module Types = C.Check fuel (classify cs definition) (C.branches shape)
  module A = AtConstructor fuel cs definition (C.low shape)
  module B = AtConstructor fuel cs definition (C.high shape)

  first = match (var 0) (arm (fields tuple bind omitted) done (var 0) end)
  at-first = computed cs (match first rs)

  record Domains : Set where
    constructor domains′
    field
      checked : Types.Certificate
      low : Witness A.Evaluation.reduce
      high : Witness B.Evaluation.reduce

    private
      typed = Types.Certificate.typed checked
    first-result = extract A.Evaluation.reduce low
    second-result = extract B.Evaluation.reduce high
    module L = A.Evaluation.Reduction first-result
    module R = B.Evaluation.Reduction second-result
    left-clause = A.same-branch (Types.Row.site′ (typed here)) first-result
    right-clause = B.same-branch (Types.Row.site′ (typed (there here))) second-result

    lower = extend (C.low shape) (L.domain ∷ [])
    upper = extend (C.high shape) (R.domain ∷ [])
    view = C.followed shape (L.domain ∷ []) (R.domain ∷ [])

module ByTag (fuel : ℕ) (cs : List T.Pattern) (rs : Rows) = Discriminate fuel cs rs C.bits
module ByCases (fuel : ℕ) (cs : List T.Pattern) (rs : Rows) (xs ys : List T.Pattern) =
  Discriminate fuel cs rs (C.variants xs ys)
