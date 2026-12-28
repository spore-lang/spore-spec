{-# OPTIONS --safe --without-K #-}

-- Identify both maps of internal univalence in the two-run
-- model. Glue the endpoint system with its actual relation.
-- Transport the equivalence evidence on the decoded Path.
module Cartesian.PairedPath where

open import Foundation
open import Cartesian.Faces using (Dim; end; var)
open import Cartesian.Decision using (Decide)
open import Cartesian.Paired hiding (classifies)
open import Cartesian.PairedUnivalence using (module Types; module Pred)
open import Cartesian.PointedGlue using (Univalence)
open import Cartesian.Higher using (encode; decode; forth)
open import Cartesian.Relations using (move)
import Cartesian.PairedEdges as Edges
import Cartesian.PairedGlue as Glue
import Cartesian.GluePath as Axis
import Cartesian.CoeEquiv as Coe
open import PathRules using (Rules; module Derived)

module For (M : Rules) (V : Set) {J i} (u : Univalence i) (A B : Pair J i) where
  open Derived M using (funext)
  module X = Axis.For M V u (left A) (left B) using (Ends; decide; id-equiv; module AtEquiv)
  module Y = Axis.For M V u (right A) (right B) using (id-equiv; module AtEquiv)
  module D = Glue.With M V u using (module Base; module Fixed)
  module Base = D.Base B using (read)
  module Line = D.Base (pull {K = J × Dim V} fst B) using (System; module System; module Given)
  module Edge = Edges.For M V (universe J i) using
    (Table; table; Edge; Boundary; classify; one; two; left-edge; right-edge; module AtTarget)
  open Types M V u A B using (P; ua; forward; round-equiv; round-path)
  open Pred V A B using (E)

  code : ∀ {K} → Pair K i → Value (universe K i)
  code T = together (left T) (right T) (relates T)
  module Target = Edge.AtTarget (code A) (code B) using (recover; attach)
  classify = Edge.classify (code A) (code B)
  edge : Value P → Edge.Edge (code A) (code B)
  edge = decode classify

  module AtEquiv (e : Value E) where
    id-equiv : Value (Pred.E V B B)
    id-equiv = together X.id-equiv Y.id-equiv (snd (D.Fixed.centre (relates B)))

    system : Line.System (λ p → X.Ends (snd p))
    Line.System.side system (α , end false) _ = Base.read A e α
    Line.System.side system (α , end true) _ = Base.read B id-equiv α
    Line.System.side system (α , var v) ()
    Line.System.agrees system (α , end _) _ _ = refl
    Line.System.agrees system (α , var v) ()

    module G = Line.Given system (λ p → X.decide (snd p)) using (G; face; equivalent)
    module F = X.AtEquiv (first e) using (glued; table; right; right-shared; reconstruct)
    module H = Y.AtEquiv (second e) using (glued; table; right; right-shared; reconstruct)
    table = Edge.table (code G.G)

    private
      -- Both right endpoint paths project to identities. The
      -- left ones can act nontrivially on the relation.
      at-target : Target.attach F.glued H.glued ≡ table
      at-target = trans (cong (λ r → F.table , H.table , r)
        (cong₂ (λ p q → move Cartesian.Relations.Rel (sym p) (sym q) (relates B))
          F.right-shared H.right-shared))
        (cong₂ (λ x y → (fst F.table , x) , (fst H.table , y) , relates B)
          (funext λ α → funext λ { (end false) → refl ; (end true) → refl ; (var v) → refl })
          (funext λ α → funext λ { (end false) → refl ; (end true) → refl ; (var v) → refl }))

    reconstruct : fst (edge (ua e)) ≡ table
    reconstruct = trans (Target.recover (edge (ua e))) (trans (cong₂ Target.attach
      (trans (Edge.left-edge (code A) (code B) (ua e)) F.reconstruct)
      (trans (Edge.right-edge (code A) (code B) (ua e)) H.reconstruct)) at-target)

    private
      pack : ∀ t → fst (edge (ua e)) ≡ t → Edge.Edge (code A) (code B)
      pack t p = t , subst (Edge.Boundary (code A) (code B)) p (snd (edge (ua e)))
      retained : ∀ t p → pack t p ≡ edge (ua e)
      retained ._ refl = refl

    glued = pack table reconstruct
    classifies : encode classify glued ≡ ua e
    classifies = trans (cong (encode classify) (retained table reconstruct)) (forth classify (ua e))

  module Coercion (eq : Decide V) where
    module C = Coe.From M eq {J} {i} using (actual; computes)
    -- Rewrite the whole pair of terms, not just the forward functions.
    actual : Value P → Value E
    actual p = together (C.actual (left A) (left B) (first p))
      (C.actual (right A) (right B) (second p))
      (move (relates E) (sym (cong fst (C.computes (left A) (left B) (first p))))
        (sym (cong fst (C.computes (right A) (right B) (second p)))) (holds (forward p)))

    computes : ∀ p → actual p ≡ forward p
    computes (together (refl , _) (refl , _) _) = refl
