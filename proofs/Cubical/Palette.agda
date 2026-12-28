{-# OPTIONS --safe --cubical #-}

-- The hidden change of colours is the path for Boolean negation.
module Cubical.Palette where

open import Foundation
open import Cartesian.Uniform using (Kan; Line)
open import Cartesian.ProgramKan using (module Power; module Theorem)
open import Cartesian.Presentation using (Map; at; module Retract)
open import Cartesian.Container using (IsSet)
open import Task.Tree using (Signature; Command)
import Cartesian.Dependent
import Cartesian.UniverseBoundary as Limits
import Cartesian.RawBoundary as Raw
import Cartesian.Sections as Sections
import Cartesian.Changing as Changing
import Cartesian.ChangingProgram as Moving
open import Cartesian.Hidden as Hidden using ()
open import Cartesian.BindAxis using (module Lost)
open import Cartesian.Palette using (colours; module Example)
open import Cartesian.Corners using (module Proof)
open import Cartesian.CornerProduct using (module Test)
open import Cartesian.Context using (Transport; module Over)
open import Cubical.ProbeUniverse using (module Local)
open import Cubical.Kernel using (model; module Bridge)
open import Cubical.Identity using (transport)
open import Cubical.Glue using (negation; to-path; flip-via-id; distinct-loops)
open import Cubical.Singular using (Segment; ends; shrink; module FamiliesAt; module Detect)
open import Cubical.Erasure using (Empty)
open import Cartesian.Marked as Marked using (Mark)
open import Cartesian.Corners using (domain; eq)
open import Cartesian.ProbeTypes using (family; BasedFamily)
open import Cartesian.MovingArrow using (module Theory)

private
  computes : ∀ {X Y : Set} (q : X ≡ Y) (x : X) → cast q x ≡ transport (λ T → T) q x
  computes refl x = refl

twist : Bool ≡ Bool
twist = Bridge.path-to-id (to-path negation)
flips : cast twist true ≡ false
flips = trans (computes twist true) (Bridge.path-to-id flip-via-id)

private
  module Square = Example model twist flips using (no-kan; no-universe; module Classifier; module P)

-- Even the full raw test on a product need not test the constant
-- argument slice of its return family.
module Global = Sections.Example model twist flips
  using (constant; domain; higher; undecidable; no-fibre; module With)
module Slice (S : Signature) (s : IsSet (Command S)) = Global.With S s
  using (pure; protected; at-bool-pure; at-bool-protected)

impossible : ¬ Kan colours
impossible = Square.no-kan

-- These are the codes of the classifier whose raw filling fails.
-- Their identities still classify equivalences at each world.
module CodesAt (w : Cartesian.Uniform.World Bool) = Local (Square.P.Query w) lzero

no-universe : ¬ Kan Square.Classifier.Type.object
no-universe = Square.no-universe

-- Neither changing the protocol nor choosing a different natural
-- representation of the functions can rescue this particular raw
-- return type. Only constant functions and unit application are used.
module Protected (S : Signature) (commands : IsSet (Command S)) where
  module P = Theorem.For model S commands colours using (programs; reflect)

  no-program : ¬ Kan P.programs
  no-program K = impossible (P.reflect K)

  module Unit = Power.AtLine model ⊤ P.programs

  no-arrow : ¬ Kan Unit.functions
  no-arrow K = no-program (Unit.reflect tt K)

  any : ∀ {i} {A : Line Bool i} (constant : Map P.programs A) (call : Map A P.programs) →
        (∀ w t z → at call w t (at constant w t z) ≡ z) → ¬ Kan A
  any constant call beta K = no-program (Retract.transfer constant call beta K)

-- Both premises hold in the original square. Neither product has
-- raw Kan there. The stronger premise in all changed contexts fails.
module Corners where
  module Input = Proof model using (A; B; transport; kan; scoped)
  module Bad = Test model twist flips using (no-pi; module Protected; module Specialize)
  module Again = Bad.Specialize

  domain-kan : Kan Input.A
  domain-kan = Input.kan
  scoped : Over.Filling Input.transport Input.B
  scoped = Input.scoped
  no-pi = Bad.no-pi
  module Runtime (S : Signature) (commands : IsSet (Command S)) = Bad.Protected S commands

  not-stable : ∀ (D : Transport Again.A′) → ¬ Over.Filling D Again.B′
  not-stable = Again.no-scoped

-- Discarding the other readings would reject this arrow. The
-- open probe sees all predicates; an endpoint in the same cube
-- pins the shared type to Bool. Input true is still new at corners.
module Together where
  open FamiliesAt using (Context) renaming (local to position)
  D : Context Bool → family domain (lsuc lzero)
  D a = Marked.data-at (Detect.twisted (snd a))
  module TestAt = Marked.Proof model Bool using (local; module Open)

  too-strong : ¬ BasedFamily domain (Marked.data-at Bool)
  too-strong = TestAt.Open.not-each true twist flips

  shared-higher : IsSet (fst (Marked.data-at Bool) false) → Empty
  shared-higher h = distinct-loops (Bridge.id-set→set h _ _)

  module Runtime (S : Signature) (commands : IsSet (Command S)) where
    module T = Theory.For model Segment ends (λ s → Bridge.path-to-id (shrink s))
      Bool eq S commands (λ _ → domain) D using (module Run; module AtCube)
    module P = T.AtCube position using (object; local; module Exact; computes; natural-call; quiet)

    whole : Kan P.object
    whole = P.local TestAt.local

    module Stable = P.Exact.Build (T.Run.protected TestAt.local) using (all; module Along)

-- Rebinding a parameter tests more than substitution of names.
module MissingEndpoint = Lost model using (no-coe; impossible; module Fixed; module Classified)

-- A reading present in the code but absent on every actual cube
-- makes even the rebinding tests on actual arguments insufficient.
module MissingArgument where
  open Hidden.Given model public using (never; no-cover; module Domain; returns; module AllNames)
  open Hidden.Given.Counter model twist flips public using (module Pure; module Protected)

-- Valid inputs to both constructors can coexist with a failure
-- of raw filling at the sum, or at the classifier of such inputs.
module AtType = Raw.For model eq twist flips using (module Universe; module Arrow)
module LimitsAt = Limits.Example model twist flips using (module Sum; module Classifier)

module New where
  open Changing.Example model public using (no-origin; distinct; merge; argument; returns; module Form)
  module Run (S : Signature) (s : IsSet (Command S)) where
    module F = Changing.Example.Runtime model S s using (module Active; higher; nested; no-force)
    open F public using (nested; no-force)
    module Program = Moving.For.Run model S s using (same-arrow; same-result; actual; returns; quiet)
    open F.Active public using (whole; coe; natural-call; apply-fill; module Reindex; module Change)
    open Changing.Example model using (next; start₀; new)
    higher : IsSet (Cartesian.Dependent.Fib F.Active.returns next start₀ new) → Empty
    higher h = distinct-loops (Bridge.id-set→set (F.higher h) _ _)
