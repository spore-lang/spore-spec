{-# OPTIONS --safe --cubical #-}

-- Probe examples and their prerequisites, checked independently of
-- the larger development of coherent products.
module Cubical.Probes where

open import Foundation
import CartesianFaces
open import Cartesian.Faces using (end; var)
import Cartesian.Filling
open import Cartesian.Uniform using (Kan; generic)
import PathRules
import Cartesian.Coherence
open import Cartesian.Container using (IsSet)
open import Cartesian.Dependent using (Fib)
import Cartesian.Kripke
open import Task.Tree using (∅; Command)
import Cartesian.Guarded
import Cartesian.GuardedLimit
import Cartesian.Argument
import Cartesian.RuntimeArrow
import Cartesian.Reversible
import Cartesian.Context
import Cartesian.Branch
import Cartesian.Exponential
import Cartesian.Bits
import Cartesian.FunctionExamples as Functions
import Cartesian.Decision
import Cartesian.Components
import Cartesian.Profiles as Profiles
import Cartesian.Probe

open import Cubical.Erasure using (Empty)
open import Cubical.Kernel using (model; module Bridge)
open import Cubical.Glue using (distinct-loops)

private
  discrete : IsSet (Command ∅)
  discrete {()} p q

-- A changing domain, with a dependent result that is not a set
-- even at a single cube. The reversible presentation needs no
-- uniqueness assumption on paths in the universe of small types.
module Moving where
  Value : Bool → Set₁
  Value false = (X : Set) → X
  Value true = Set

  module D = Functions.Switch model ∅ discrete {X = Bool} Value using (whole; module T; module H)
  module Identify = Functions.Switch.Reindex model ∅ discrete {X = Bool} Value {⊤} (λ _ → var tt)
    using (substitute)
  moving-arrow : Kan D.H.P.functions
  moving-arrow = D.whole

  multiple : IsSet (Fib D.T.B generic (end false) true) → Empty
  multiple h = distinct-loops (Bridge.id-set→set h _ _)

  open Identify public using (substitute)

-- A different non-invertible domain: the profile loop has no
-- preimage, and its own return fibre is the universe of small types.
module NewInput where
  Value : Bool → Set₁
  Value false = Set
  Value true = (X : Set) → X

  module L = Profiles.Higher model ∅ discrete Value using (module H; module Instance)
  module D = L.Instance Bool using (whole; module B)
  whole-arrow : Kan (L.H.functions {Bool})
  whole-arrow = D.whole

  higher : IsSet (Fib D.B.B Profiles.wide (end false) Profiles.loop) → Empty
  higher h = distinct-loops (Bridge.id-set→set h _ _)

  module Merge = Profiles.Higher.Reindex model ∅ discrete Value {Bool} {⊤} (λ _ → var tt)
    using (substitute)
  open Merge public using (substitute)
