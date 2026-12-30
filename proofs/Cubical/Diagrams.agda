{-# OPTIONS --safe --cubical --two-level #-}

-- Check the higher families, guarded examples and probes together.
-- Import each independent result and the modules used by the clients below.
module Cubical.Diagrams where

import Foundation
import Cartesian.Faces
import Cartesian.Decision
import Cartesian.Pointed
import Cartesian.LocalTest
import Cartesian.PointedEquality

import Cartesian.ConnectedLimit
import Cartesian.EmbeddedApplication
import Cartesian.ProgramFill
import Cartesian.MachineFill
import Cartesian.ApplyFill
import Cartesian.RealizeTerms
import Cartesian.PathSystem
import Cartesian.FixedApplication
import Cartesian.GlueFixed
import Cartesian.GlueCoe
import Cartesian.Isolation
import Cartesian.RuntimeEquivalence
import Cartesian.OrderExample

import Cartesian.ObserverTransport
import Cartesian.Observers
import Cartesian.ObserverExamples
import Cartesian.ObserverWalls
import Cartesian.SourceLoop
import Cartesian.StrictProjection
import Cartesian.ProjectionExamples
import Cartesian.BoundaryExamples
import Cartesian.ListExamples
import Cartesian.CallExamples
import Cartesian.ExpressionExamples
import Cartesian.LocalObserver
import Cartesian.PairedFunction

import Cubical.Guarded
import Cubical.Probes
import Cubical.Kernel
import Cubical.Embedded
import Cubical.Merging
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
