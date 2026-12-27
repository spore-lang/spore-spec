{-# OPTIONS --safe --without-K #-}

-- Path.to_equiv is coe_equiv on the decoded line, including
-- the proof transported along the family of maps out of the source.
module Cartesian.CoeEquiv where

open import Foundation
open import Cartesian.Faces using (Dim; end)
open import Cartesian.Decision using (Decide)
open import Cartesian.Pointed using (Type; El; U)
import Cartesian.PointedKan
import Cartesian.Uniform
open import Cartesian.PointedEdges using (module Edges)
open import Cartesian.PointedEquiv using (identity; apply; module Internal)
open import Cartesian.PointedComposition using (module Operations)
open import Cartesian.PointedTransport using (module Run)
open import Cartesian.UniverseComposition using (module For)
open import Cartesian.Higher using (decode)
open import PathRules using (Rules; module Derived)

module From (M : Rules) {V} (eq : Decide V) {J i} where
  open Derived M using (funext)
  open Internal V using (module Pair; module Types)
  open Operations eq using (module Along)
  module T = Edges M V (U J i) using (Table; side; Boundary; classify)

  module AlongLine (w : T.Table) (r : Dim V) where
    A : Dim V → Type J i
    A t = fst w , λ α → snd w α t
    module Step α = For.Line M eq (snd w α) r using (equiv; map; evidence; transported; diagonal-mark)
    module Target t = Pair (A r) (A t) using (F; E; qualify; project; test)
    forward : ∀ t → El (Target.F t)
    forward t = id , λ α → snd (Step.map α t) tt
    equiv : ∀ t → El (Target.E t)
    equiv t = identity (fst w) , λ α → snd (Step.equiv α t) tt
    projects : ∀ t → Target.project t (equiv t) ≡ forward t
    projects t = refl
    diagonal : equiv r ≡ Target.qualify r (id , λ _ _ → id) (snd (identity (fst w)))
    diagonal = cong (identity (fst w) ,_) (funext Step.diagonal-mark)

    -- The mark is the one specified by the actual quantified
    -- contractible-fibre predicate at the current forward map.
    proof-at : ∀ α t → Step.evidence α t ≡
      snd (Target.test t) α id (snd (forward t) α) (snd (identity (fst w)))
    proof-at α t = refl
    transported : ∀ t → (λ α → Along.coe (Step.evidence α) r t (snd (snd (equiv r) α))) ≡
      (λ α → snd (snd (equiv t) α))
    transported t = funext λ α → Step.transported α t

  along : (A B : Type J i) → Σ T.Table (T.Boundary A B) → El (Pair.E A B)
  along ._ ._ (w , refl , refl) = AlongLine.equiv w (end false) (end true)

  actual : (A B : Type J i) → El (Types.P A B) → El (Pair.E A B)
  actual A B p = along A B (decode (T.classify A B) p)
  computes : ∀ A B p → actual A B p ≡ Types.forward A B p
  computes (_ , _) (._ , _) (refl , _) = refl

module AtContext (M : Rules) {V} (eq : Decide V) {X i} where
  open Internal V using (module Pair)
  module D = Run M eq {X} {i} using (module Edge; through; edge; coe; across; line)
  module C = From M eq {X → Dim V} {i} using (along; actual; computes)

  acts : ∀ A B w a → apply A B (Pair.project A B (C.along A B w)) a ≡ D.through A B w a
  acts ._ ._ (w , refl , refl) a =
    sym (Cartesian.PointedKan.Cubes.For.cross M eq (D.line w) Cartesian.Uniform.generic a)

  coe : ∀ A B p a → apply A B (Pair.project A B (C.actual A B p)) a ≡ D.coe A B p a
  coe A B p = acts A B (D.edge A B p)
