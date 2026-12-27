{-# OPTIONS --safe --without-K #-}

-- The pure input is presented by its cubical descent cells. This
-- changes which data count as one value. Equality of vertices alone
-- cannot supply the extensionality used in the Cartesian proof.
module Cartesian.CoherentArrow where

open import Foundation
open import Cartesian.Faces using (Dim; act-dim)
open import Cartesian.Uniform hiding (base; back)
open import Cartesian.Context
open import Cartesian.Dependent using (Family; Fib; push)
open import Cartesian.Container using (IsSet)
open import Cartesian.Generic using (project; module Steps)
open import Cartesian.Kripke using (AtDim; arrow; hit; module Category; Product; at-dim; one; _∙_)
open import Cartesian.Reversible using (module LawsOver)
open import Cartesian.Strings using (Base; Cells; module Resolve; module Chains)
open import Cartesian.Currying using (module Section)
open import Cartesian.Descent using (Limit)
import Cartesian.RuntimeArrow
open import Cartesian.Traces using (module Trees)
open import Cartesian.TraceLimit using (module Commuting)
open import Cartesian.Higher using (Iso; compose; encode; decode; back; forth)
open import Cartesian.Exponential using (module Guard; module Substitution)
open import PathRules using (Rules; module Derived)
open import Task.Tree using (Signature; Command)

-- The full index of local arguments and all Cartesian substitutions.
-- Only the equations correcting arguments must be proof independent
-- for this construction of the indexing category.
module Points (R : Rules) {X i} {A : Line X i} (L : Laws A)
              (cells : ∀ w t → IsSet (El A w t)) where
  open Steps L
  module C = Category R

  private
    module Pair (a b : Point A) where
      Valid : AtDim {w = cube a} {cube b} (target a) (target b) → Set i
      Valid f = res A (arrow f) (hit f) (arg a) ≡ arg b

      make : ∀ f → Valid f → Step a b
      make f = step (arrow f) (hit f)

      recover : ∀ {f g} (p : Valid f) (q : Valid g) → f ≡ g → make f p ≡ make g q
      recover {f} p q refl = cong (make f) (cells _ _ p q)

    ext : ∀ {a b : Point A} {f g : Step a b} → project f ≡ project g → f ≡ g
    ext {a} {b} {f} {g} = Pair.recover a b {project f} {project g} (value f) (value g)

  base : Base (lsuc lzero ⊔ i) i
  Base.Point base = Point A
  Base.Hom base = Step
  Base.unit base = identity
  Base._∙_ base = then-step
  Base.left base f = ext (C.left (project f))
  Base.right base f = ext (C.right (project f))
  Base.assoc base f g h = ext (C.assoc (project f) (project g) (project h))

-- A chart can also send the actual steps to a smaller diagram,
-- e.g. the walking collision. No factorization of queries is used.
record Chart {X i k l} {A : Line X i} (L : Laws A) (C : Base k l) :
             Set (lsuc lzero ⊔ i ⊔ k ⊔ l) where
  open Steps L
  field
    index : Point A → Base.Point C
    along : ∀ {a b} → Step a b → Base.Hom C (index a) (index b)
    stays : ∀ a → along (identity a) ≡ Base.unit C (index a)
    joins : ∀ {a b c} (f : Step a b) (g : Step b c) →
            Base._∙_ C (along f) (along g) ≡ along (then-step f g)
open Chart public

actual : ∀ (R : Rules) {X i} {A : Line X i} (L : Laws A) cells →
         Chart L (Points.base R L cells)
index (actual R L cells) = id
along (actual R L cells) = id
stays (actual R L cells) a = refl
joins (actual R L cells) f g = refl

module Build (R : Rules) (S : Signature) (commands : IsSet (Command S))
             {X i k l j} {A : Line X i} {L : Laws A} (D : Transport A)
             {C : Base k l} (J : Chart L C) (B : Cells C j) (U : Set) where
  module Y = Resolve R B U using (diagram; Code; restrict; identity; composite; module E)
  module I = Chains.Over C U using (connected; prepend)
  module AtIndex (a : Point A) =
    Commuting R S commands (I.connected R (index J a)) (Y.diagram (index J a))
      using (programs; whole; get)

  payload : Family A (lsuc lzero ⊔ k ⊔ l ⊔ j)
  Fib payload w t x = Y.Code (index J (point w t x))
  push payload {w} {v} f {t} {u} e {x} {y} p =
    Y.restrict (along J (step {a = point w t x} {b = point v u y} f e p))

  module O = LawsOver L using (Displayed; identity; composition)
  displayed : O.Displayed payload
  O.identity displayed w t x g =
    trans (cong (λ h → Y.restrict h g) (stays J (point w t x))) (Y.identity g)
  O.composition displayed {w} {v} {z} f g {t} {u} {r} e d {x} {y} {h} p q a =
    let s = step {a = point w t x} {b = point v u y} f e p
        b = step {a = point v u y} {b = point z r h} g d q in
    trans (Y.composite (along J s) (along J b) a) (cong (λ k → Y.restrict k a) (joins J s b))

  module G = Guard R S commands L D payload using (unchanged)
  module T = Cartesian.RuntimeArrow.Runtime R S commands payload using
    (Trace; computation; stage; View; observe; truncate; module Equality)
  small : ∀ w t x → IsSet (Fib payload w t x)
  small w t x = Y.E.small (index J (point w t x))
  module Π = Guard.Cubes R S commands L D payload small using (functions; traces; kan; module Concrete)
  module P = Product Π.Concrete.represent using (call; abstract-op; restrict-op; commutes; current)

  -- The actual result is equivalent to the collection of programs
  -- at all strings of restrictions, with all probes and faces.
  Answer : Point A → Set (lsuc lzero ⊔ k ⊔ l ⊔ j)
  Answer a = Limit (AtIndex.programs a)

  rep : ∀ a → Iso (T.Trace (cube a) (target a) (arg a)) (Answer a)
  rep a = compose (Trees.ActualAt.representation R S commands payload (cube a) (target a) (arg a)) (AtIndex.whole a)

  module Curry = Section R T.computation Π.traces Answer rep

  -- Projecting to a particular cell after restriction is just
  -- prepending a step to that cell, at the level of full programs.
  moves : ∀ {a b} (f : Step a b) (z : T.Trace (cube a) (target a) (arg a)) d →
          fst (encode (rep b) (push T.computation (map-w f) (aim f) (value f) z)) d ≡
          fst (encode (rep a) z) (I.prepend (along J f) d)
  moves {a} {b} f z d =
    Trees.Project.exact R S commands payload (map-w f) (aim f) (value f) (AtIndex.get b d) z

  module K (pure : Over.Filling D payload) (stable : Compare.Preserved D D stay G.unchanged pure pure) where
    whole : Kan Π.functions
    whole = Π.kan pure stable

    module Reindex {Z} (δ : X → Dim Z) where
      module Pδ = Pullback R δ D using (D′; σ)
      module F = Substitution R S commands L D payload δ using (B′; payload; law′; module New)

      module Again (new : Over.Filling Pδ.D′ F.B′)
                   (fixed-new : Compare.Preserved Pδ.D′ Pδ.D′ stay F.New.unchanged new new)
                   (agrees : Compare.Preserved D Pδ.D′ Pδ.σ F.payload pure new) where
        module Proof = Substitution.Stable.From R S commands L D payload δ pure new stable fixed-new agrees small
          using (change; uniform; substitute; module PullTube)
        open Proof public using (change; uniform; substitute; module PullTube)
