{-# OPTIONS --safe --without-K #-}

-- Arbitrary higher spaces of values and of comparison paths.
-- Connectedness identifies the *control trees* only.
module Cartesian.TraceLimit where

open import Foundation
open import Cartesian.Container using (IsSet)
open import Cartesian.Descent using (Graph; Connected; Diagram; Limit)
open import Cartesian.Traces using (module Trees)
open import Cartesian.Leaves using (module Control)
open import Cartesian.ConnectedLimit using (module Laws)
open import Cartesian.Higher using (Iso)
open import Cartesian.Singular using (module Orders)
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules)

module Commuting (R : Rules) (S : Signature) (commands : IsSet (Command S))
                 {i j} {G : Graph i} (conn : Connected G) (D : Diagram G j) where
  open Trees R S commands using (Program; View; module Map)
  open Control R S commands
  open Laws R using (module Polynomial)

  module All = Polynomial.For.Via Tree discrete-tree Leaf conn D
    Program (λ f → Map.lift f) Colour.representation Change.natural
  open All public using (read; get) renaming (exact to whole; lifted to programs)
  module Higher = Orders whole

  module Depth (n : ℕ) = Polynomial.For.Via (Shape n) (discrete-shape n) (Place n) conn D
    (λ X → View X n) (λ f → Map.go f n) (λ X → Colour.finite X n) (λ f → Change.visible f n)

  finite : ∀ n → Iso (View (Limit D) n) (Limit (Depth.lifted n))
  finite = Depth.exact
