{-# OPTIONS --safe --without-K --two-level #-}

-- The argument of the displayed composition is itself a path of
-- identity proofs about the input closure. The continuation consumes
-- both its index and its proof in the dependent fibre.
module Cartesian.LocalObserver where

open import Foundation hiding (cast)
open import Task.Tree using (Signature; Command)
open import Purity.Lattice using (pure)
open import Cartesian.Faces using (Dim; end)
open import Cartesian.Decision using (Decide)
open import Cartesian.ObserverSyntax using (module Language; strict; line)
import Cartesian.ObserverExamples as Examples
import Cartesian.ObserverSides as Sides
import Cartesian.Observers as Observers
import Cartesian.ObserverComposition as H
import Cartesian.BoundaryExamples as Wall
open import Cartesian.PointedEquality using (keep; other)
open import Cartesian.Paired using () renaming (first to lhs)
open import Cartesian.PointedGlue using (Univalence)
open import Cartesian.Container using (IsSet)
open import PathRules using (Rules)

module For (M : Rules) (S : Signature) (s : IsSet (Command S))
    {V} (dv : Decide V) (u : ∀ {i} → Univalence i) where
  J = ⊤ → Dim V
  open Language S hiding (A; B; i)
  open Examples.For M S s J V u using (Δ₀; captured)
  open Observers.For M S s J V u using (empty; module Boolean)
  open Sides.Syntax S ⊤ using (Program; finish)
  module Sem = Sides.For M S s {⊤} dv u using (run; module Varying; module Observe)
  module C = H.For.Observe M S s {⊤} dv u {Γ = ε} (atom ⊤) (atom Bool) empty using (ctx)
  module Test = Sem.Observe {Γ = ε} (atom ⊤) (atom Bool) empty using (independent)

  A = Eq strict captured captured
  b = same strict captured
  a = convert (convert b line) strict
  B : Ty (Δ₀ ▻ A) lzero
  B = Eq strict top top
  f : Tm Δ₀ pure (Arr pure A B)
  f = lam (same strict top)
  y = app f a
  module Local = Wall.Example.LeftWall S A B a b (round b line) f y (same line y) using (next; box)

  Γ₂ = Δ₀ ▻ Sum A B
  pair : Tm Γ₂ pure (Sum (A [ drop ]) (B [ under drop A ]))
  pair = cast (sum-sub drop) top
  left-end = first pair
  proof = cast (eq-sub drop) left-end
  witness = cast (eq-sub (single left-end)) (cast (sub-cong (eq-sub (under drop A)) (single left-end))
    (second pair))
  -- Transport through the witness about the proof, and through
  -- the proof about the closure. Neither transport calls it.
  inspect : Tm Γ₂ pure (atom Bool)
  inspect = cast atom-sub (transport (atom Bool) witness (cast (inverse atom-sub)
    (cast atom-sub (transport (atom Bool) proof (cast (inverse atom-sub) (literal true))))))
  program : Program Bool Δ₀
  program = Local.next (finish inspect)
  independent = Test.independent program

  module Run (answer : Bool) where
    γ = lhs (C.ctx (Boolean.now answer))
    -- The same section has different local reflexivity marks.
    output = Sem.Varying.filled Local.box γ
    index = λ i → fst (snd output (λ _ → end i))
    at-zero : index false ≡ other
    at-zero = refl
    at-one : index true ≡ keep
    at-one = refl
    observed : Sem.run program γ ≡ true
    observed = refl
