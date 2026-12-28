{-# OPTIONS --safe --cubical #-}

-- Equality and transport for the actual codes at every probe
-- world, including all extensions of the shared type.
module Cubical.ProbeUniverse where

open import Foundation
open import Cartesian.Higher using (Iso; encode; decode; forth)
open import Cartesian.ProbeTypes using (Code; Value)
open import Cartesian.Singular using (module Orders; module CodePaths; module Cubes)
open import Cartesian.Uniform using (World; Names; Coord; El)
open import Cartesian.Faces using (Dim)
open import Cartesian.Decision using (Decide)
open import Cartesian.MovingProbe using (module Cubical)
open import Cubical.Kernel using (model)
open import Cubical.MatchingUniverse using (System; module Extend; plain)
open import Agda.Builtin.Cubical.Glue using (_≃_)
open System

module Local (J : Set) (i : Level) where
  S : System (Code J i) Value
  S = Extend.step (plain i) J

  -- The comparison is over the image of each shared value.
  E : Code J i → Code J i → Set i
  E (X , A) (Y , B) = Σ (X ≃ Y) λ e → ∀ ρ x → A ρ x ≃ B ρ (fst e x)

  univalent : ∀ X Y → Iso (X ≡ Y) (E X Y)
  univalent = paths-of S
  module Higher X Y = Orders (univalent X Y)

  ua : ∀ X Y → E X Y → X ≡ Y
  ua X Y = decode (univalent X Y)

  action : ∀ X Y → E X Y → Value X → Value Y
  action X Y (e , h) (x , k) = fst e x , λ ρ → fst (h ρ x) (k ρ)

  compute : ∀ X Y e x → subst Value (ua X Y e) x ≡ action X Y e x
  compute X Y e x = trans (transport S (ua X Y e) x)
    (cong (λ d → action X Y d x) (forth (univalent X Y) e))

-- A section of codes in the moving classifier. The equivalences
-- need not be constant over parameter valuations.
module Moving {k} (I : Set k) (ends : Bool → I) (shrink : ∀ s → ends false ≡ s)
              (Z : Set) {U} (eq : Decide U) where
  open Cubical model I ends shrink Z eq using (Position; module Universe)
  open Cubes model I ends shrink using (Shape)
  module Cell {X} (P : Position X) (i : Level) (w : World X) (t : Coord w) where
    module Type = Universe P i
    module L = Local (Names w → Dim U) i
    module S = CodePaths model (Shape (Names w)) _ Value L.E L.univalent L.action L.compute
    C = El Type.U.object w t

    univalent : ∀ (A B : C) → Iso (A ≡ B) (S.Equiv A B)
    univalent = S.Pair.univalent
    module Higher A B = Orders (univalent A B)

    compute : ∀ (A B : C) e x →
      subst (Type.decode w t) (decode (univalent A B) e) x ≡
      (λ p → L.action (A p) (B p) (e p) (x p))
    compute = S.Pair.compute
