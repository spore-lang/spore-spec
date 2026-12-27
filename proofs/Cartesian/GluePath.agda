{-# OPTIONS --safe --without-K #-}

-- The inverse to path-to-equivalence is actually the line glued
-- from the two endpoint clauses. Compare the entire encoded Path,
-- including its interior readings and both endpoint attachments.
module Cartesian.GluePath where

open import Foundation
open import Cartesian.Pointed hiding (computes)
open import Cartesian.PointedEquiv using (identity; apply; module Internal)
open import Cartesian.PointedEdges using (module Edges)
open import Cartesian.PointedGlue using (Univalence; module Shared; module Row)
open import Cartesian.GlueTerms using (module Over)
open import Cartesian.Faces using (Dim; end; var)
open import Cartesian.PointedTransport using (module Run)
open import Cartesian.PointedEquality using (module Lines)
open import Cartesian.Higher using (encode; decode; back)
open import Cartesian.Decision using (Decide)
open import PathRules using (Rules)

module For (R : Rules) (V : Set) {J i} (u : Univalence i) (A B : Type J i) where
  open Internal V using (module Pair; module Types)
  open Shared (fst B) using (Shape; centre; module Given)
  open Given u using (path; align; orientation; straight)
  open Pair A B using (E)
  module Edge = Edges R V (U J i) using (Table; Boundary; classify; side; reads)
  module U₀ = Types.Given A B (u (fst A) (fst B)) using (inverse; ua)
  module Base = Over R V B using (clause)
  module Axis = Over R V (pull {V = J × Dim V} fst B) using (System; module System; module With)

  private
    Data : Shape → Set (lsuc i)
    Data s = ∀ α → Row.Data V (snd B α) s
    code : ∀ s → Data s → Type J i
    code s d = fst s , λ α → fst (d α)
    adjust : ∀ {s} → centre ≡ s → Data s → Data centre
    adjust p d α = subst (Row.Data V (snd B α)) (sym p) (d α)
    endpoint : ∀ {s} (p : centre ≡ s) (d : Data s) → code centre (adjust p d) ≡ code s d
    endpoint refl d = refl
    shared : ∀ {s} (p : centre ≡ s) (d : Data s) → cong fst (endpoint p d) ≡ cong fst p
    shared refl d = refl

  Ends : Dim V → Set
  Ends (end b) = ⊤
  Ends (var v) = ⊥
  decide : ∀ t → Dec (Ends t)
  decide (end b) = yes tt
  decide (var v) = no id

  id-equiv : El (Pair.E B B)
  id-equiv = Pair.qualify B B (id , λ _ _ → id) (snd (identity (fst B)))

  module AtEquiv (e : El E) where
    system : Axis.System (λ p → Ends (snd p))
    Axis.System.side system (α , end false) _ = Base.clause A e α
    Axis.System.side system (α , end true) _ = Base.clause B id-equiv α
    Axis.System.side system (α , var v) ()
    Axis.System.agrees system (α , end _) p q = refl
    Axis.System.agrees system (α , var v) ()

    module G = Axis.With u system (λ p → decide (snd p)) using (G; unglue; face)
    table : Edge.Table
    table = fst G.G , λ α t → snd G.G (α , t)

    private
      s : Shape
      s = fst A , fst e
      l : Data s
      l α = snd A α , snd e α
      r : Data centre
      r α = snd B α , snd id-equiv α

    left : Edge.side table false ≡ A
    left = endpoint (align s) l
    right : Edge.side table true ≡ B
    right = endpoint (align centre) r
    glued : Σ Edge.Table (Edge.Boundary A B)
    glued = table , left , right

    private
      p = U₀.inverse (fst e)
      left-shared : sym (cong fst left) ≡ p
      left-shared = trans (cong sym (shared (align s) l)) (orientation s)
      inverse : ∀ {X Y : Set i} (d : X ≡ Y) → d ≡ sym (sym d)
      inverse refl = refl
      id-right : ∀ {X Y : Set i} (d : X ≡ Y) → trans d refl ≡ d
      id-right refl = refl

    right-shared : cong fst right ≡ refl
    right-shared = trans (shared (align centre) r) (cong (cong fst) straight)

    classifies : encode (Edge.classify A B) glued ≡ U₀.ua e
    classifies = trans (Edge.reads A B table left right) (cong₂ _,_
      (trans (cong₂ trans left-shared right-shared) (id-right p))
      (cong (λ q α v → subst (λ X → X → Pointed i) q (snd B α))
        (trans (inverse (cong fst left)) (cong sym left-shared))))

    reconstruct : decode (Edge.classify A B) (U₀.ua e) ≡ glued
    reconstruct = trans (cong (decode (Edge.classify A B)) (sym classifies))
      (back (Edge.classify A B) glued)

module RunGlue (R : Rules) {V} (eq : Decide V) {X i} (u : Univalence i)
    (A B : Type (X → Dim V) i) where
  open Internal V using (module Pair; module Types)
  open Pair A B using (E; project)
  open For R V u A B using (module AtEquiv)
  open Types.Given A B (u (fst A) (fst B)) using (ua)
  open Lines V using (Path)
  module C = Run R eq {X} {i} using (through; edge; coe; module Along; module Edge)
  module T = C.Along.Given A B (u (fst A) (fst B)) using (actual; converted)

  -- The line on which coe actually runs can be reconstructed from
  -- the resulting Path with both of its endpoint equations intact.
  reconstruct : ∀ e → C.edge A B (ua e) ≡ AtEquiv.glued e
  reconstruct = AtEquiv.reconstruct

  run : El E → El A → El B
  run e = C.through A B (AtEquiv.glued e)
  computes : ∀ e x → El (Path B (run e x) (apply A B (project e) x))
  computes e x = subst (λ t → El (Path B (C.through A B t x) (apply A B (project e) x)))
    (reconstruct e) (T.actual e x)

  converted : ∀ e x → El (Path B (C.Along.via-id A B (ua e) x) (apply A B (project e) x))
  converted = T.converted
