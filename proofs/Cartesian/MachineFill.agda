{-# OPTIONS --safe --without-K #-}

-- Compare machine semantics with substitution and filling. The
-- observers are Purity.Partial's adaptive finite experiments.
module Cartesian.MachineFill where

open import Foundation
open import Cartesian.Pointed using (Type; Family; basepoint; pull; module Runtime)
open import Cartesian.Decision using (Decide)
open import Cartesian.ProbeTypes using (module Model)
open import Cartesian.Axis using (module Display)
open import Cartesian.OpenMap using (module Sections)
open import Cartesian.PointedKan using (module Cubes)
open import Cartesian.MachineTerms using (module For)
open import Cartesian.Unfold using (module Semantics)
open import Cartesian.Leaves using (module Control)
open import Cartesian.Container using (IsSet)
open import Cartesian.Dependent using (Fib; push)
open import Cartesian.Uniform using (El; res; Tube; Filler; fill; ren; _⇒_)
open import Cartesian.Faces using (Dim; Cof; act-dim)
open import Task.Tree using (Signature; Command)
import Purity.Partial as P
open import PathRules using (Rules; module Derived)

module RulesAt (R : Rules) {V} (eq : Decide V) (S : Signature) (s : IsSet (Command S)) where
  open Derived R using (funext)
  open Display R eq using (Place)
  open Model R eq using (Env)
  open For R S s using (Driver; module Driver; module In; module Local)
  open Driver
  open Semantics R S s using (module From; module AtType; module Relabel)
  open Control R S s using (module Colour)
  open Runtime R S s using (protected)

  module Machine {X h i k} (Γ : Type (Env X) h)
      (A : Family (pull {V = Place X} fst Γ) i) (Z : Family (pull {V = Place X} fst Γ) k)
      (d : Driver (pull fst Γ) A Z) where
    Γ⁺ = pull {V = Place X} fst Γ
    module Step α z u = Local.Pointed (λ b → fst (snd A α z u b)) (λ x → fst (snd Z α z u x))
      (command d z) (update d α z u) (λ b → basepoint (snd A α z u b)) (λ x → basepoint (snd Z α z u x))
      using (Preserves; all)

    -- Only this interchange of execution with state filling needs
    -- a preservation hypothesis on the machine instructions.
    module Given (p : ∀ α z u → Step.Preserves α z u) where
      module Change = Sections R eq Γ Z (protected Γ⁺ A)
        (λ z x → Colour.read (fst A z) (From.run (command d z) x))
        (λ α z u x v l → Local.mark (λ b → fst (snd A α z u b)) (λ y → fst (snd Z α z u y))
          (command d z) (update d α z u) (fst l) x v (snd l))
        (λ α z u x → funext λ l → Step.all α z u (p α z u) (fst l) x (snd l))
        using (module Given; module F)
      module Box (r : Dim X) (φ : Cof X) (a : Change.F.AtDim r) (b : Change.F.Box.Walls r φ a) where
        module Right = Change.Given r φ a b using (walls; result; computes)
        commute : In.body Γ⁺ A Z d (Change.F.Box.fill r φ a b) ≡ Right.result
        commute = Right.computes

  -- For arbitrary functions, including ones not presented by a
  -- driver, moving a call preserves each delay and interaction.
  module Application {X i j} (A : Type (Place X) i) (D : Family A j) where
    module F = Cubes.Program R eq A D S s using (line; call; natural-call; apply-fill; returns)
    module Input = Cubes.For R eq A using (line)
    test : ∀ w t → El F.line w t → (a : El Input.line w t) → P.Probe S → P.Observation S (Fib F.returns w t a)
    test w t g a p = P.observe p (AtType.out (Fib F.returns w t a)) (F.call w t g a)

    module Along {w v} (f : w ⇒ v) {t u}
       (e : act-dim (ren f) t ≡ u)
       {x y} (a : res Input.line f {t} e x ≡ y) where
      send = push F.returns f {t} e {x} {y} a
      related : ∀ g p → P.Agrees (λ b c → send b ≡ c) (test w t g x p)
        (test v u (res F.line f {t} e g) y p)
      related g p = subst (λ z → P.Agrees (λ b c → send b ≡ c) (test w t g x p)
        (P.observe p (AtType.out (Fib F.returns v u y)) z))
        (F.natural-call f {t} e g a) (Relabel.probes send p (F.call w t g x))

    new-input : ∀ {r φ} {b : Tube F.line r φ} (d : Filler b)
      {w v} (f : w ⇒ v) {t u}
      (e : act-dim (ren f) t ≡ u) y p →
      test v u (res F.line f {t} e (fill d w t)) y p ≡ test v u (fill d v u) y p
    new-input d {v = v} f {t} {u} e y p = cong (P.observe p (AtType.out (Fib F.returns v u y)))
      (F.apply-fill d f {t} e y)
