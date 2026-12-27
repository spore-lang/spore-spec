{-# OPTIONS --safe --without-K --two-level #-}

module Everything where

import CartesianFaces
import Consistency
import Examples
import Foundation
import Model
import PathRules
import Paths
import Replay
import Syntax

import Arithmetic.DirectedRounding
import Arithmetic.Euclidean
import Arithmetic.Integer
import Arithmetic.Kernel
import Arithmetic.Natural
import Arithmetic.Primitive

-- Load Cartesian dependencies before their clients. With interface
-- writes disabled, a deep import can otherwise repeat the same checks.
import Cartesian.Faces
import Cartesian.Filling
import Cartesian.Uniform
import Cartesian.Coherence
import Cartesian.Container
import Cartesian.Bits
import Cartesian.Cells
import Cartesian.Cover
import Cartesian.Extension
import Cartesian.Checking
import Cartesian.Glue
import Cartesian.Substitution
import Cartesian.Guarded
import Cartesian.GuardedLimit
import Cartesian.GuardedExamples
import Cartesian.Execution
import Cartesian.Store
import Cartesian.StoreExecution
import Cartesian.StoreExtension
import Cartesian.StoreHeap
import Cartesian.StoreExamples
import Cartesian.Dependent
import Cartesian.Argument
import Cartesian.RuntimeArrow
import Cartesian.ArrowExamples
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
import Cartesian.Inverse
import Cartesian.FiniteArrow
import Cartesian.Generic
import Cartesian.Variable
import Cartesian.GenericArrow
import Cartesian.GenericSubstitution
import Cartesian.Descent
import Cartesian.Strings
import Cartesian.TraceLimit
import Cartesian.Currying
import Cartesian.CoherentArrow
import Cartesian.Holonomy
import Cartesian.FunctionExamples
import Cartesian.Components
import Cartesian.Profiles
import Cartesian.Probe

import Data.Array
import Data.CheckClosure
import Data.Decision
import Data.Dickson
import Data.FinitePowers
import Data.Indices
import Data.Induction
import Data.Kernel
import Data.Matrix
import Data.Measures
import Data.Mutual
import Data.Positivity
import Data.SizeChange
import Data.WellFounded

import Erasure.Calling
import Erasure.Cleanup
import Erasure.Closure
import Erasure.Constraints
import Erasure.Demand
import Erasure.Guarded
import Erasure.Layout
import Erasure.Partial
import Erasure.Saturation

import Evidence.Completion
import Evidence.Convoy
import Evidence.Coverage
import Evidence.Decision
import Evidence.Matrix
import Evidence.Ordered
import Evidence.Tuple

import Inference.Diagnostic
import Inference.Evaluation
import Inference.Grouping
import Inference.Interpretation
import Inference.Opacity
import Inference.Overload
import Inference.Principal
import Inference.Substitution
import Inference.Unique

import Kernel.Boundary
import Kernel.Carrier
import Kernel.Certificate
import Kernel.Dependencies

import Levels.Decision
import Levels.Formation
import Levels.Instantiation
import Levels.NoResizing
import Levels.Order

import Platform.Bytes
import Platform.Capture
import Platform.Contract
import Platform.Encoding
import Platform.Instances
import Platform.Process
import Platform.Resources
import Platform.Services
import Purity.Lattice
import Purity.Partial
import Purity.Reference
import Purity.ReferencePath
import Purity.Symbolic

import Task.Cancellation
import Task.CleanupDriver
import Task.Desugar
import Task.Machine
import Task.Ownership
import Task.Pending
import Task.Race
import Task.Release
import Task.Resumption
import Task.Stream
import Task.Structured
import Task.Submission
import Task.Ticket
import Task.Tree

import Views.Endomorphisms
import Views.Families
import Views.Polarity
import Views.Recursive
import Views.Specialization
import Views.Structure
import Views.Variance
