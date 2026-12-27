{-# OPTIONS --safe --without-K #-}

-- The reindexed generator need not be the pullback of a previously
-- chosen one. Evaluate its entire query in the old representation.
module Cartesian.GenericSubstitution where

open import Foundation
open import Cartesian.Faces using (Dim; act-dim; var)
open import Cartesian.Uniform
open import Cartesian.Context
open import Cartesian.Dependent using (Family)
open import Cartesian.Kripke using (Product; at-dim; one; _∙_)
open import Cartesian.Reversible using (module LawsOver)
open import Cartesian.Generic using (Generators; module Represent; query; project)
open import Cartesian.Container using (IsSet)
open import Cartesian.Exponential using (module Substitution)
open import PathRules using (Rules; module Derived)
open import Task.Tree using (Signature; Command)

module PullGenerators (R : Rules) (S : Signature) (commands : IsSet (Command S))
                      {X Y i j k} {A : Line X i} (law : Laws A) (D : Transport A)
                      (G : Generators A k) {B : Family A j} (displayed : LawsOver.Displayed law B)
                      (δ : X → Dim Y) where
  module M = Substitution R S commands law D B δ
  open M using (B′; law′; pull-dim; compose)
  open Pullback R δ D
  open Derived R using (funext)
  module O = Represent R law G (LawsOver.Guarded.full law R S commands displayed)

  module To {l} (G′ : Generators A′ l) (displayed′ : LawsOver.Displayed law′ B′) where
    module N = Represent R law′ G′ (LawsOver.Guarded.full law′ R S commands displayed′)
    open Generators G′
    copy : (a : Point A′) → O.Result (input σ a) → N.Result a
    copy a = M.Sδ.M.Point.lift (cube a) {target a} refl {arg a} refl

    change : Change (sub δ) O.functions N.functions
    apply change w {t} refl z u =
      let a = top w t u in copy a (O.eval z (input σ a) (pull-dim (leg w t u)))

    at-query : ∀ {w t} (z : O.Code (pull δ w) t) a (f : query {w = w} t a) →
      N.eval (apply change w refl z) a f ≡ copy a (O.eval z (input σ a) (pull-dim f))
    at-query {w} {t} z a f = via (locate w t a f) (arrives w t a f)
      where
        via : ∀ y → reach y ≡ f →
              N.read (apply change w refl z) a y ≡ copy a (O.eval z (input σ a) (pull-dim f))
        via (u , g) p = M.Sδ.RestrictStep.trace (map-w g) (aim g) (value g)
          (trans (O.after z _ (pull-dim (leg w t u)) (back-step g))
            (cong (O.eval z (input σ a)) (trans (compose (leg w t u) (project g)) (cong pull-dim p))))

    moves : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u)
            (z : O.Code (pull δ w) t) →
      res N.functions f e (apply change w refl z) ≡ apply change v refl (res O.functions (pull-map δ f) e z)
    moves {w} {v} f {t} {u} e z = funext λ l →
      let a = top v u l
          g = leg v u l
          h = at-dim f e
      in trans (at-query z a (h ∙ g))
        (cong (copy a) (trans (cong (O.eval z _) (sym (compose h g)))
          (sym (O.again (pull-dim h) z _ (pull-dim g)))))

    module Fill (K : Over.Filling D B) (K′ : Over.Filling D′ B′)
                (s : Compare.Preserved D D stay M.Old.unchanged K K)
                (s′ : Compare.Preserved D′ D′ stay M.New.unchanged K′ K′)
                (preserves : Compare.Preserved D D′ σ M.payload K K′) where
      module Both = M.Stable K K′ s s′ preserves

      evaluation : ∀ w t z x →
        Both.transfer w t (Product.call O.represent (pull δ w) t z) x ≡
        Product.call N.represent w t (apply change w refl z) x
      evaluation w t z x = sym (trans (at-query z a (one t))
        (cong (λ k → copy a (O.eval z (input σ a) k))
          (cong (λ b → at-dim (move var b) (id-dim t)) (unit-map w))))
        where a = point w t x

      module Result = Both.Represented O.represent N.represent change moves evaluation
      open Result public using (uniform; substitute; module PullTube)
