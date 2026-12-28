{-# OPTIONS --safe --without-K #-}

-- Kan filling is both preserved and reflected by the actual trace
-- construction. No prior stability or restriction laws are needed.
module Cartesian.ProgramKan where

open import Foundation
open import Cartesian.Faces using (end; act-dim)
open import Cartesian.Uniform
open import Cartesian.Filling using (Box)
open import Cartesian.Higher using (Iso; iso; encode)
open import Cartesian.Bundle using (module Sum; module Compare)
open import Cartesian.Presentation using (Map; at; carries; tube; module Retract;
  Equivalent; cells; commuting; module From; module To; module SquareOf)
open import Cartesian.Container using (IsSet)
open import Cartesian.Traces using (module Trees)
open import Cartesian.Leaves using (module Control)
open import Cartesian.Guarded using (cut; module Model)
open import Cartesian.Dependent using (Family; Section; val; moves; along)
open import Cartesian.RuntimeArrow using (module Runtime)
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules; module Derived)
open Box

private
  variable
    X Y : Set
    i j : Level

module Power (R : Rules) (P : Set) where
  open Derived R using (funext)

  module AtLine {X i} (A : Line X i) where
    functions : Line X i
    El functions w t = P → El A w t
    res functions f e g p = res A f e (g p)

    evaluate : P → Map functions A
    at (evaluate p) w t g = g p
    carries (evaluate p) f e g = refl

    constant : Map A functions
    at constant w t x _ = x
    carries constant f e x = refl

    reflect : P → Kan functions → Kan A
    reflect p = Retract.transfer constant (evaluate p) (λ _ _ _ → refl)

    whole : Kan A → Kan functions
    fill (whole K b) w t p = fill (K (tube (evaluate p) b)) w t
    same (whole K b) w = funext λ p → same (K (tube (evaluate p) b)) w
    on-wall (whole K b) w t h = funext λ p → on-wall (K (tube (evaluate p) b)) w t h
    natural (whole K b) f e = funext λ p → natural (K (tube (evaluate p) b)) f e

  module Across {X Y i j} {A : Line X i} {B : Line Y j}
                {d : Index X Y} (h : Change d A B) where
    module U = AtLine A
    module V = AtLine B
    conversion : Change d U.functions V.functions
    apply conversion w e x p = apply h w e (x p)
    match : ∀ {r φ} {b : Tube U.functions r φ} {c} → Matches conversion b c → ∀ p →
            Matches h (tube (U.evaluate p) b) (tube (V.evaluate p) c)
    caps (match m p) w = cong (λ f → f p) (caps m w)
    walls (match m p) w e l n = cong (λ f → f p) (walls m w e l n)

    preserves : ∀ {K : Kan A} {L : Kan B} → Preserves h K L → Preserves conversion (U.whole K) (V.whole L)
    preserves stable m w e = funext λ p → stable (match m p) w e

module Theorem (R : Rules) (S : Signature) (commands : IsSet (Command S)) where
  module M = Trees R S commands
  open Control R S commands
  open Model R S commands using (done)
  open M using (Program; module T)

  -- This one shape has a return at depth one. It is never chosen
  -- by inspecting a trace or by executing an arbitrary function.
  returned : Tree
  T.observe returned zero = cut
  T.observe returned (suc n) = done , λ _ → tt
  T.truncate returned zero = refl
  T.truncate returned (suc n) = refl

  leaf : Leaf returned
  leaf = zero , tt , tt

  module For {X i} (A : Line X i) where
    programs : Line X i
    El programs w t = Program (El A w t)
    res programs f e = M.Map.lift (res A f e)

    module AtShape s = Power.AtLine R (Leaf s) A
    module Polynomial = Sum AtShape.functions
    rep : Equivalent programs Polynomial.total
    cells rep w t = Colour.representation (El A w t)
    commuting rep f e z = Change.natural (res A f e) z

    whole : Kan A → Kan programs
    whole K = From.transfer rep (Polynomial.whole discrete-tree (λ s → AtShape.whole s K))

    reflect : Kan programs → Kan A
    reflect K = AtShape.reflect returned leaf
      (Polynomial.Reflect.reflect returned discrete-tree (To.transfer rep K))

  module Across {X Y i j} {A : Line X i} {B : Line Y j} {d : Index X Y} (u : Change d A B) where
    module L = For A
    module N = For B
    module AtShape s = Power.Across R (Leaf s) u
    module Poly = Compare L.AtShape.functions N.AtShape.functions d id AtShape.conversion

    conversion : Change d L.programs N.programs
    apply conversion w e = M.Map.lift (apply u w e)

    module Square = SquareOf L.rep N.rep conversion Poly.conversion
      (λ w e z → sym (Change.natural (apply u w e) z))

    module Stable (K : Kan A) (H : Kan B) (stable : Preserves u K H) where
      old : Kan L.Polynomial.total
      old = L.Polynomial.whole discrete-tree (λ s → L.AtShape.whole s K)
      new : Kan N.Polynomial.total
      new = N.Polynomial.whole discrete-tree (λ s → N.AtShape.whole s H)
      step : ∀ s → Preserves (AtShape.conversion s) (L.AtShape.whole s K) (N.AtShape.whole s H)
      step s = AtShape.preserves s {K} {H} stable
      lower : Preserves Poly.conversion old new
      lower = Poly.whole discrete-tree discrete-tree (λ s → L.AtShape.whole s K) (λ s → N.AtShape.whole s H) step
      preserves : Preserves conversion (L.whole K) (N.whole H)
      preserves = Square.preserves {old} {new} lower

  -- Pass from closed traces to the actual family in RuntimeArrow.
  module Along {X i j} {A : Line X i} (B : Family A j) (a : Section A) where
    module Actual = Runtime R S commands B
    module P = For (along B a)
    module AtPoint w t = M.ActualAt B w t (val a w t)
    module ProgramMap {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u) =
      M.Project B f {t} e (moves a f {t} e) id

    rep : Equivalent (along Actual.computation a) P.programs
    cells rep w t = AtPoint.representation w t
    commuting rep f {t} e z = trans (sym (M.map-unit _)) (ProgramMap.exact f {t} e z)

    whole : Kan (along B a) → Kan (along Actual.computation a)
    whole K = From.transfer rep (P.whole K)

    reflect : Kan (along Actual.computation a) → Kan (along B a)
    reflect K = P.reflect (To.transfer rep K)
