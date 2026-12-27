{-# OPTIONS --safe --without-K #-}

-- Specialize relation preservation to the actual terms of the
-- pointed universe. In particular changing eliminators or running
-- fresh-name coercion on a Glue line cannot bypass the relation.
module Cartesian.PairedUnivalence where

open import Foundation
open import Cartesian.Paired
open import Cartesian.PairedEquality using (module From)
open import Cartesian.PointedEquiv using (module Internal; identity; path-to-equiv; apply)
open import Cartesian.PointedGlue using (Univalence)
open import Cartesian.RelatedUnivalence using (module For)
import Cartesian.Relations as Rel
import Cartesian.GluePath as Glue
open import Cartesian.PointedTransport using (module Run)
open import Cartesian.Faces using (Dim)
open import Cartesian.Decision using (Decide)
open import PathRules using (Rules)

private
  variable
    J : Set
    i j : Level

maps : Pair J i → Pair J j → Pair J (i ⊔ j)
maps A B = Π A (constant A B)

act : (A : Pair J i) (B : Pair J j) → Value (maps A B) → Value A → Value B
act A B f x = together (apply (left A) (left B) (first f) (first x))
  (apply (right A) (right B) (second f) (second x)) (holds f _ _ (holds x))

module Pred (V : Set) {J i j} (A : Pair J i) (B : Pair J j) where
  module F = Internal.Pair V (left A) (left B) using (test; project)
  module G = Internal.Pair V (right A) (right B) using (test; project)
  test : FamilyAt (maps A B) (i ⊔ j)
  test = family F.test G.test (λ f g → Rel.Pair.test (relates A) (relates B))
  E = extend (maps A B) test
  project : Value E → Value (maps A B)
  project e = together (F.project (first e)) (G.project (second e)) (fst (holds e))

module Types (M : Rules) (V : Set) {J i} (u : Univalence i) (A B : Pair J i) where
  private
    code : Pair J i → Value (universe J i)
    code T = together (left T) (right T) (relates T)
  P = From.Path V (universe J i) (code A) (code B)
  open Pred V A B using (E; project)
  module F = Internal.Types V (left A) (left B) using (to-equiv; module Given)
  module G = Internal.Types V (right A) (right B) using (to-equiv; module Given)
  module F₀ = F.Given (u _ _) using (to-path; univalent; round-path; round-equiv)
  module G₀ = G.Given (u _ _) using (to-path; univalent; round-path; round-equiv)
  module H = For.Change M u (relates A) (relates B) using
    (forward; inverse; univalent; round-path; round-equiv)

  to-equiv : Value (maps P E)
  to-equiv = together F.to-equiv G.to-equiv H.forward
  to-path : Value (maps E P)
  to-path = together F₀.to-path G₀.to-path H.inverse
  univalent : Value (fibre (maps P E) (Pred.test V P E) to-equiv)
  univalent = together F₀.univalent G₀.univalent H.univalent

  forward : Value P → Value E
  forward = act P E to-equiv
  ua : Value E → Value P
  ua = act E P to-path
  round-path : ∀ p → Value (From.Path V P (ua (forward p)) p)
  round-path p = together (F₀.round-path (first p)) (G₀.round-path (second p))
    (H.round-path _ _ (holds p))
  round-equiv : ∀ e → Value (From.Path V E (forward (ua e)) e)
  round-equiv e = together (F₀.round-equiv (first e)) (G₀.round-equiv (second e))
    (H.round-equiv _ _ (holds e))

  transport : Value P → Value A → Value B
  transport p = act A B (project (forward p))

module Coercion (M : Rules) {V} (eq : Decide V) {X i} (u : Univalence i) (A B : Pair (X → Dim V) i) where
  open Types M V u A B using (P; transport; ua)
  open Pred V A B using (E)
  module C = Run M eq {X} {i} using (coe; agrees; edge; through; module Along)
  module F = Glue.RunGlue M eq u (left A) (left B) using (run; reconstruct)
  module G = Glue.RunGlue M eq u (right A) (right B) using (run; reconstruct)

  coe : Value P → Value A → Value B
  first (coe p x) = C.coe (left A) (left B) (first p) (first x)
  second (coe p x) = C.coe (right A) (right B) (second p) (second x)
  holds (coe p x) = Rel.move (relates B)
    (cong fst (sym (C.agrees (left A) (left B) (first p) (first x))))
    (cong fst (sym (C.agrees (right A) (right B) (second p) (second x)))) (holds (transport p x))

  via-id : Value P → Value A → Value B
  first (via-id p x) = C.Along.via-id (left A) (left B) (first p) (first x)
  second (via-id p x) = C.Along.via-id (right A) (right B) (second p) (second x)
  holds (via-id p x) = Rel.move (relates B)
    (cong fst (sym (C.Along.bridge (left A) (left B) (first p) (first x))))
    (cong fst (sym (C.Along.bridge (right A) (right B) (second p) (second x)))) (holds (transport p x))

  glue : Value E → Value A → Value B
  first (glue e x) = F.run (first e) (first x)
  second (glue e x) = G.run (second e) (second x)
  holds (glue e x) = Rel.move (relates B)
    (cong (λ d → fst (C.through (left A) (left B) d (first x))) (F.reconstruct (first e)))
    (cong (λ d → fst (C.through (right A) (right B) d (second x))) (G.reconstruct (second e)))
    (holds (coe (ua e) x))
