{-# OPTIONS --safe --without-K #-}

-- Check the dependent product constructions together. The shared
-- dependencies come first to avoid rechecking them along deep
-- imports when the interface cache is disabled.
module Cartesian.Products where

import Foundation
import PathRules
import Task.Tree
import CartesianFaces
import Cartesian.Faces
import Cartesian.Filling
import Cartesian.Uniform
import Cartesian.Coherence
import Cartesian.Container
import Cartesian.Bits
import Cartesian.Cover
import Cartesian.Guarded
import Cartesian.GuardedLimit
import Cartesian.Dependent
import Cartesian.Argument
import Cartesian.RuntimeArrow

import Cartesian.Kripke
import Cartesian.Context
import Cartesian.Branch
import Cartesian.Exponential
import Cartesian.Reversible
import Cartesian.Transition
import Cartesian.Square
import Cartesian.Collision
import Cartesian.Associativity
import Cartesian.Higher
import Cartesian.Singular
import Cartesian.FamilySpace
import Cartesian.Inverse
import Cartesian.FiniteArrow
import Cartesian.Generic
import Cartesian.Variable
import Cartesian.GenericArrow
import Cartesian.GenericSubstitution
import Cartesian.Descent
import Cartesian.Strings
import Cartesian.TraceLimit
import Cartesian.InternalArrow
import Cartesian.Currying
import Cartesian.CoherentArrow
import Cartesian.Holonomy
import Cartesian.FunctionExamples
import Cartesian.Components
import Cartesian.Profiles
import Cartesian.Probe
