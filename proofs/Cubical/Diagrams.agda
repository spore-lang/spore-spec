{-# OPTIONS --safe --cubical --two-level #-}

-- Higher families with noninvertible transitions. Load common
-- dependencies first so each source file is checked once.
module Cubical.Diagrams where

import Foundation
import CartesianFaces
import Cartesian.Faces
import Cartesian.Filling
import Cartesian.Uniform
import PathRules
import Cartesian.Coherence
import Cartesian.Container
import Cartesian.Bits
import Cartesian.Decision
import Cartesian.Cover
import Cartesian.Clauses
import Cartesian.Dependent
import Cartesian.Argument
import Cartesian.Kripke
import Cartesian.Context
import Task.Tree
import Purity.Partial
import Purity.Lattice
import Cartesian.Guarded
import Cartesian.GuardedLimit
import Cartesian.RuntimeArrow
import Cartesian.Reversible
import Cartesian.Transition
import Cartesian.Descent
import Cartesian.Strings
import Cartesian.Higher
import Cartesian.Singular
import Cartesian.FamilySpace
import Cartesian.Directed
import Cartesian.Free
import Cartesian.Stages
import Cartesian.Square
import Cartesian.Collision
import Cartesian.Presentation
import Cartesian.Homogeneous
import Cartesian.Varying
import Cartesian.Bundle
import Cartesian.Anchored
import Cartesian.Cocycle
import Cartesian.ReindexBundle
import Cartesian.ProbeSpace
import Cartesian.ProbeTypes
import Cartesian.FourEdges
import Cartesian.ProbeTest
import Cartesian.MovingProbe
import Cartesian.Traces
import Cartesian.ProgramSections
import Cartesian.VaryingArrow
import Cartesian.Leaves
import Cartesian.ProgramKan
import Cartesian.Sequencing
import Cartesian.Command
import Cartesian.Unfold
import Cartesian.Grafting
import Cartesian.ProbeFamily
import Cartesian.Axis
import Cartesian.FrozenProbe
import Cartesian.ProbeArrow
import Cartesian.ArrowTest
import Cartesian.Observed
import Cartesian.BindAxis
import Cartesian.AxisProduct
import Cartesian.BindProduct
import Cartesian.ProbeLines
import Cartesian.BoundNames
import Cartesian.FibrantProbe
import Cartesian.ProbeContext
import Cartesian.Pointed
import Cartesian.PointedKan
import Cartesian.Monodromy
import Cartesian.OpenBox
import Cartesian.OpenTerms
import Cartesian.OpenProducts
import Cartesian.Slice
import Cartesian.LocalTest
import Cartesian.Sections
import Cartesian.PointedEquality
import Cartesian.PointedEdges
import Cartesian.PointedEquiv
import Cartesian.PointedTransport
import Cartesian.Embedding
import Cartesian.ConnectedLimit
import Cartesian.EmbeddedProducts
import Cartesian.InternalArrow
import Cartesian.EmbeddedApplication
import Cartesian.EmbeddedPath
import Cartesian.OpenMap
import Cartesian.ProtectedTerms
import Cartesian.ProgramFill
import Cartesian.MachineTerms
import Cartesian.MachineFill
import Cartesian.ApplyFill
import Cartesian.Tagged
import Cartesian.FillComparison
import Cartesian.RealizeTerms
import Cartesian.PointedComposition
import Cartesian.FixedTerms
import Cartesian.FaceCases
import Cartesian.CheckSystem
import Cartesian.PathSystem
import Cartesian.FixedApplication
import Cartesian.PointedGlue
import Cartesian.GlueTerms
import Cartesian.UniverseComposition
import Cartesian.CoeEquiv
import Cartesian.GluePath
import Cartesian.GlueFixed
import Cartesian.GlueCorrection
import Cartesian.GlueCoe
import Cartesian.Relations
import Cartesian.RelatedFunction
import Cartesian.RelatedEquiv
import Cartesian.RelatedUnivalence
import Cartesian.Paired
import Cartesian.Graded
import Cartesian.CallOrder
import Cartesian.PairedEquality
import Cartesian.PairedUnivalence
import Cartesian.Isolation
import Cartesian.RuntimeEquivalence
import Cartesian.OrderExample
import Cartesian.ObserverSyntax
import Cartesian.ObserverOperations
import Cartesian.ObserverEquality
import Cartesian.ObserverInduction
import Cartesian.ObserverFunction
import Cartesian.ObserverUnivalence
import Cartesian.ObserverModel
import Cartesian.ObserverTransport
import Cartesian.Observers
import Cartesian.ObserverExamples
import Cartesian.ObserverComposition
import Cartesian.ObserverSystem
import Cartesian.ObserverWalls
import Cartesian.SideTerms
import Cartesian.CheckSides
import Cartesian.SideExamples
import Cartesian.SideModel
import Cartesian.SideFill
import Cartesian.SideSection
import Cartesian.SideSyntax
import Cartesian.SideInterpretation
import Cartesian.FibreRules
import Cartesian.FibreFill
import Cartesian.FibreSection
import Cartesian.SourceFibre
import Cartesian.ObserverSides
import Cartesian.SourceLoop
import Cartesian.BoundaryTerms
import Cartesian.BoundaryRules
import Arithmetic.Natural
import Arithmetic.Integer
import Arithmetic.Euclidean
import Arithmetic.Primitive
import Syntax
import Data.Induction
import Model
import Cartesian.Extension
import Cartesian.Projection
import Cartesian.BoundaryModel
import Cartesian.CanonicalExtension
import Cartesian.RefineExtension
import Cartesian.Checking
import Cartesian.BoundaryView
import Cartesian.StrictProjection
import Cartesian.Reachable
import Cartesian.ProjectionExamples
import Cartesian.SourceBoundary
import Cartesian.SourceClauses
import Cartesian.BoundaryExamples
import Cartesian.LocalObserver
import Cartesian.PairedEdges
import Cartesian.PairedFunction
import Cartesian.PairedGlue
import Cartesian.PairedPath
import Cartesian.RawBoundary
import Cartesian.Changing
import Cartesian.ChangingProgram
import Cartesian.UniverseBoundary
import Cartesian.ReturnProduct
import Cartesian.MovingArrow
import Cartesian.Evaluation
import Cartesian.Matching
import Cartesian.Palette
import Cartesian.Corners
import Cartesian.Hidden
import Cartesian.Marked
import Cartesian.CornerProduct
import Cartesian.MatchingArrow
import Cartesian.Silent
import Cartesian.Diamond
import Cubical.Identity
import Cubical.Kan
import Cubical.Kernel
import Cubical.Erasure
import Cubical.Glue
import Cubical.Singular
import Cubical.Embedded
import Cubical.FreeProduct
import Cubical.FreeUniverse
import Cubical.DirectedArrow
import Cubical.Merging
import Cubical.MatchingUniverse
import Cubical.ProbeUniverse
import Cubical.PointedUniverse
import Cubical.InternalUnivalence
import Cubical.Diamond
import Cubical.Palette

module LocalObserver = Cartesian.LocalObserver.For Cubical.Kernel.model
  Cartesian.OrderExample.S Cartesian.OrderExample.s Cartesian.BoundaryExamples.single
  Cubical.InternalUnivalence.external using (independent; module Run)

module DiagonalUse = Cartesian.ProjectionExamples.Diagonal using (accepted; witness)
module CheckedViews = Cartesian.ProjectionExamples.ViewsAt Cubical.Kernel.model using (reordered; distinct)
module Duplicate = Cartesian.ProjectionExamples.Duplicate Cubical.Kernel.model
  Cubical.Palette.twist Cubical.Palette.flips using (different; identical)

module Order (J : Set) = Cartesian.OrderExample.Run Cubical.Kernel.model J using (order)

module Clients (J V : Set) where
  open Foundation using (Bool; true; false; _≡_; refl; trans)
  open Cubical.InternalUnivalence using (external)
  open Cubical.Palette using (twist; flips)
  open Cartesian.OrderExample using (S; s; fetch)
  open Cartesian.Observers.For.Boolean Cubical.Kernel.model S s J V external public
    using (no-force; no-demote; no-equivalence; no-path; no-id)
  open Cartesian.ObserverExamples.For Cubical.Kernel.model S s J V external public
    using (constant; returned)
  open Cartesian.ObserverExamples.For.Request Cubical.Kernel.model S s J V external fetch public using (once)
  module Test = Cartesian.ObserverExamples.For.RoundTrip Cubical.Kernel.model S s J V external
    using (run; computes)
  flipped : Test.run twist ≡ false
  flipped = trans (Test.computes twist) flips
  unchanged : Test.run refl ≡ true
  unchanged = Test.computes refl

-- Individual identity equivalences and constant pure observations
-- are not sufficient if each comparison has two distinct witnesses.
module Comparisons (J V : Set) where
  open Foundation using (Bool; true; false; ¬_; _≡_)
  open Cartesian.OrderExample using (S; s)
  open Cartesian.Isolation.For.Boolean Cubical.Kernel.model S s J using (A; D)
  open Cubical.InternalUnivalence using (external)
  open Cartesian.RuntimeEquivalence.For Cubical.Kernel.model V S s A D public
    using (self; module Counterexample)
  private
    different : ¬ (false ≡ true)
    different ()
  module Two = Counterexample Bool false true different using (blind; separate; no-equivalence; no-path; no-id)
  no-path = Two.no-path external
  no-id = Two.no-id external

module Walls (X V : Set) (eq : Cartesian.Decision.Decide V) (b : Foundation.Bool) where
  open Cubical.InternalUnivalence using (external)
  open Cartesian.OrderExample using (S; s)
  open Cartesian.FixedApplication.Universe Cubical.Kernel.model eq public using ()
    renaming (different to different-compositions)
  open Cartesian.ObserverWalls.For.Induction Cubical.Kernel.model S s {X} eq external b public
    using (strict-computes; path-computes) renaming (different to different-readings)
  open Cartesian.ObserverWalls.For.Case Cubical.Kernel.model S s {X} eq external b public
    using (distinct; observed)

-- Compute both decisions. No side proofs about the observer
-- or equalities between the interpreted paths are supplied.
module CheckedSystems (V : Set) (eq : Cartesian.Decision.Decide V) where
  open Foundation using (⊤; tt; yes; _≡_; refl; fst; false)
  open Cartesian.Faces using (end)
  open Cubical.InternalUnivalence using (external)
  open Cartesian.OrderExample using (S; s)
  module L = Cartesian.ObserverWalls.For.Labelled Cubical.Kernel.model S s {⊤} eq external
    (λ _ _ → yes refl) tt using (module Checked; conflict)
  open L.Checked tt public using (zero-side; one-side; observed; independent)
  conflict = L.conflict (λ ())
  at-zero : fst conflict tt ≡ end false
  at-zero = refl

-- When two formerly distinct names are identified, recover the
-- actual path on the new face with its endpoint attachments.
module NewFace (V : Set) (eq : Cartesian.Decision.Decide V) where
  open Foundation using (Bool; true; false; lzero; _≡_; refl; trans; cast; fst; cong)
  open Cartesian.Faces using (Dim)
  open Cartesian.Pointed using (U)
  open Cartesian.PointedEquality using (lift; module Lines)
  open Cubical.Palette using (twist; flips)
  A = U (Bool → Dim V) lzero
  B = lift A Bool
  module Given (q : Bool ≡ Bool) where
    module D = Cartesian.PathSystem.Diagonal Cubical.Kernel.model eq A B B
      (lift (Lines.Path V A B B) q) using (recovered; classified)
    read = cast (fst D.recovered) true
    computes : read ≡ cast q true
    computes = cong (λ p → cast (fst p) true) D.classified
  flipped : Given.read twist ≡ false
  flipped = trans (Given.computes twist) flips
  unchanged : Given.read refl ≡ true
  unchanged = Given.computes refl

-- Repeat the transport through two different source expressions
-- for the side. Their common residual is computed by the checker.
module SourcePaths (V : Set) (eq : Cartesian.Decision.Decide V) where
  open Foundation using (Bool; true; false; _≡_; refl; trans; cast; Σ; _,_; fst; ¬_; sym)
  open Cartesian.OrderExample using (S; s)
  open Cubical.InternalUnivalence using (external)
  open Cubical.Palette using (twist; flips)
  module X = Cartesian.SourceLoop.Example.Given S Cubical.Kernel.model s eq external
    using (read; computes; recovered)
  flipped : X.read twist ≡ false
  flipped = trans (X.computes twist) flips
  unchanged : X.read refl ≡ true
  unchanged = X.computes refl

  -- Why the fibre equation must specify an index path. The
  -- recovered loop identifies the pairs. Using refl cannot do so.
  private
    pointed = Σ Set (λ T → T)
    total : ∀ {A B : Set} (e : A ≡ B) {x : A} {y : B} →
      cast e x ≡ y → _≡_ {A = pointed} (A , x) (B , y)
    total refl refl = refl
    different : ¬ (true ≡ false)
    different ()

  same-pair : _≡_ {A = pointed} (Bool , true) (Bool , false)
  same-pair = total (fst (X.recovered twist)) {x = true} flipped
  wrong-index : ¬ (X.read refl ≡ false)
  wrong-index e = different (trans (sym unchanged) e)
