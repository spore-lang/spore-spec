{-# OPTIONS --safe --without-K #-}

-- Realize the actual cap and the transported walls independently
-- of the interior. Interpreting the open-term rule and running the
-- Cartesian algorithm on this boundary give the same entire cube.
module Cartesian.RealizeTerms where

open import Foundation
open import Cartesian.Faces using (Dim; Cof; act-dim; act-assoc)
open import Cartesian.Uniform
open import Cartesian.Filling using (Box)
open import Cartesian.Kripke using (carry)
open import Cartesian.Decision using (Decide; module Test)
open import Cartesian.Pointed using (Type; Family; specialize; forget)
import Cartesian.Pointed as P
open import Cartesian.ProbeTypes using (module Model)
open import Cartesian.Axis using (module Display)
open import Cartesian.PointedKan using (module Cubes)
open import Cartesian.OpenTerms using (module RulesAt)
open import Cartesian.OpenBox using (module Row)
import Cartesian.FillComparison as Compare
open import PathRules using (Rules; module Derived)
open Box

module Given (R : Rules) {V} (eq : Decide V) {X h i}
    (Γ : Type (Model.Env R eq X) h)
    (A : Family (P.pull {V = Display.Place R eq X} fst Γ) i) (γ : P.El Γ) where
  open Derived R using (funext)
  open Model R eq using (Env; Query; at-probe)
  open Display R eq using (Place; read; follow; fibre)
  open Test eq using (active?)
  module C = RulesAt.Context R eq Γ A using (H; AtDim; module Box)
  A′ : Type (Place X) i
  A′ = specialize (P.pull fst Γ) A (fst γ , λ a → snd γ (fst a))
  B = forget A′
  module F = Cubes.For R eq A′ using (line; module Fill)

  module AtBox (r : Dim X) (φ : Cof X) (a : C.AtDim r) (b : C.Box.Walls r φ a) where
    z = fst a (fst γ)
    L = fibre B z
    module Check = Compare.Given R eq A′ z using (down; tagged; module AtBox)
    module Part (α : Env X) = Row.AtSource eq (C.H α (fst γ) (snd γ α)) (act-dim α r) z
      (snd a α (fst γ) (snd γ α)) using (read; applied; same; free; module System)

    private
      given = λ α → b α (fst γ) (snd γ α)

      answer : ∀ u → snd B u z
      answer u = snd (C.Box.fill r φ a b) u (fst γ) (snd γ (fst u))

      section : ∀ w t → El L w t
      section w t ρ = answer (read w t ρ)

      moves : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u) →
              res L f {t} e (section w t) ≡ section v u
      moves f {t} e = funext λ ρ → along (follow f {t} e ρ)
        where
          along : ∀ {x y} (p : x ≡ y) → subst (λ u → snd B u z) p (answer x) ≡ answer y
          along refl = refl

      low : ∀ w → El L w (start r w)
      low w ρ = let α = at-probe w ρ in
        subst (λ t → snd B (α , t) z) (sym (act-assoc ρ (env w) r)) (snd a α (fst γ) (snd γ α))

      high : ∀ w t → Side φ w → El L w t
      high w t p ρ = let α = at-probe w ρ in
        Part.read α (Part.System.side (given α) (carry (Check.down w ρ) φ p)) (act-dim ρ t)

      bottom : ∀ w → section w (start r w) ≡ low w
      bottom w = funext λ ρ → along (at-probe w ρ) (sym (act-assoc ρ (env w) r))
        where
          along : ∀ α {t} (e : act-dim α r ≡ t) → answer (α , t) ≡
            subst (λ d → snd B (α , d) z) e (snd a α (fst γ) (snd γ α))
          along α refl = Part.same α (given α) (active? φ α)

      face : ∀ w t p → section w t ≡ high w t p
      face w t p = funext λ ρ → let α = at-probe w ρ in
        Part.applied α (given α) (active? φ α) (act-dim ρ t) (carry (Check.down w ρ) φ p)

    input : Tube L r φ
    cap (box input w) = low w
    wall (box input w) = high w
    attach (box input w) p = trans (sym (face w (start r w) p)) (bottom w)
    agree (box input w) t p q = trans (sym (face w t p)) (face w t q)
    base-res input {w} {v} f = trans (cong (res L f {start r w} (at-source f r)) (sym (bottom w)))
      (trans (moves f {start r w} (at-source f r)) (bottom v))
    wall-res input {w} {v} f {t} {u} e p q = trans (cong (res L f {t} e) (sym (face w t p)))
      (trans (moves f {t} e) (face v u q))

    direct : Filler input
    fill direct = section
    same direct = bottom
    on-wall direct = face
    natural direct = moves

    module Q = Check.AtBox input using (Default; result)
    free : Q.Default direct
    free w t ρ = let α = at-probe w ρ in Part.free α (given α) (active? φ α) (act-dim ρ t)

    realized : ∀ w t → El F.line w t
    realized w t = z , section w t

    preserves : ∀ w t → realized w t ≡ fill Q.result w t
    preserves = Check.tagged input direct free
