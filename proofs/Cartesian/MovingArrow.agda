{-# OPTIONS --safe --without-K #-}

-- The product, the classifier, the boundary solver and application
-- here all refer to the same code. The protected type is not an
-- additional level or an external predicate on whole arrows.
module Cartesian.MovingArrow where

open import Foundation
open import Cartesian.Faces using (Dim; _·_)
open import Cartesian.Uniform
open import Cartesian.Container using (IsSet)
open import Cartesian.Decision using (Decide)
open import Cartesian.Dependent using (Section; val; moves; Fib)
open import Cartesian.ProbeFamily using (at-family)
open import Cartesian.ProbeTypes using (Based; BasedFamily; family; module Model)
import Cartesian.ProbeArrow as Static
open import Cartesian.ArrowTest using (module FamilyTest)
open import Cartesian.ReturnProduct using (module Probes)
open import Cartesian.ProbeTest using (module Test)
import Cartesian.MovingProbe as Moving
import Cartesian.VaryingArrow as Varying
open import Cartesian.Traces using (module Trees)
open import Cartesian.FamilySpace using (module Space)
open import Cartesian.Singular using (module Cubes)
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules; module Derived)

module Theory (R : Rules) {k} (I : Set k) (ends : Bool → I) (shrink : ∀ s → ends false ≡ s)
    (Z : Set) {U} (eq : Decide U) (S : Signature) (commands : IsSet (Command S)) where
  open Derived R using (funext)
  open Space R I ends shrink using (path; center)
  open Cubes R I ends shrink using (Shape; specialize)
  open Model R eq using (Env; pull-code; module Realize; module Reindex; AnchoredAt)
  open Moving.Cubical R I ends shrink Z eq
    using (Type; Θ; Position)
  module T = Trees R S commands using (module Silent)
  module M = Static.Interpretation R S commands using (arrow)
  module V = Varying.Interpretation R I ends shrink Z S commands using (Operation; invoke; moves; Comparison; args; functions; result; agrees)

  module For {X i j} (A : Type X i) (D : ∀ a → family (A a) j) where
    code : Type X (i ⊔ j)
    code a = M.arrow (A a) (D a)

    module AtPoint a = Static.Interpretation.Cubes.With R S commands eq (A a) (D a)
      using (returns; call; natural-call)
    operation : V.Operation (λ a → Realize.object (A a)) AtPoint.returns (λ a → Realize.object (code a))
    V.invoke operation = AtPoint.call
    V.moves operation a f {t} e g x = AtPoint.natural-call a f {t} e g {x} refl

    based : ∀ a → BasedFamily (A a) (D a) → Based (code a)
    based a = Static.Interpretation.Product.based R S commands (A a) (D a)

    -- These all refer to the actual arrow code at the centre.
    module Marks = FamilyTest R eq (A center) (D center) using (Local)
    module Run = FamilyTest.Runtime R eq (A center) (D center) S commands
      using (protected; necessary; to-pure)
    module Parts = Probes.For.AtType R eq S commands (A center) (D center)
      using (whole; reflect; PureAt; Shapes)

    module AtCube (P : Position X) where
      module Functions = Moving.Cubical.Realized R I ends shrink Z eq P code
        using (object; laws; whole; all-rows; module Problem; reflect)
      open Functions public using (object; laws; module Problem; reflect)
      module Call = Varying.Interpretation.With R I ends shrink Z S commands P operation
        using (Args; returns; call; pointwise; natural-call; apply-fill; module Each; answers)
      open Call public using (Args; returns; call; pointwise; natural-call; apply-fill)
      module Class = Moving.Cubical.Universe R I ends shrink Z eq P (i ⊔ j) using (classify; decode; computes)
      classify = Class.classify code
      computes : ∀ w t → Class.decode w t (classify w t) ≡ El object w t
      computes = Class.computes code

      -- For raw tubes it suffices to test the return action at
      -- the centre. No discreteness condition on either input.
      whole : BasedFamily (A center) (D center) → Kan object
      whole s = Functions.whole (based center s)

      local : Marks.Local → Kan object
      local s = Functions.all-rows (Run.protected s)

      module Exact = Moving.Cubical.Criterion R I ends shrink Z eq P code
        using (Raw; necessary; reduce; module Build)
      local-necessary : Decide (fst (A center)) → Exact.Raw → Marks.Local
      local-necessary equal K = Run.necessary equal (Exact.reduce K)

      -- One pure product per assignment of a control tree to
      -- each shared argument. No restriction on the input type.
      via-pure : (∀ s → Kan (Parts.PureAt s)) → Kan object
      via-pure K = Moving.Cubical.Realized.Using.E.whole R I ends shrink Z eq P code center (Parts.whole K)
      needs-pure : Kan object → ∀ s → Kan (Parts.PureAt s)
      needs-pure K = Parts.reflect (reflect center K)

      -- The section below exists for every return family.
      private
        module Quiet a = Static.Interpretation.Cubes.With.Silent.Global R S commands eq (A a) (D a)
          using (section; moves)
        at-point : ∀ a w t → El (Realize.object (code a)) w t
        at-point = Quiet.section
        travel : ∀ w t {a b} (e : a ≡ b) →
          subst (λ c → El (Realize.object (code c)) w t) e (at-point a w t) ≡ at-point b w t
        travel w t refl = refl

      silent : Section object
      val silent w t p = at-point (P w t p) w t
      moves silent {w} {v} f {t} {u} e = funext λ p →
        let a = P w t (specialize (ren f) p)
            b = P v u p
        in trans (cong (res (Realize.object (code b)) f {t} e) (travel w t (path a b)))
                 (Quiet.moves b f {t} e)

      quiet : ∀ w t x → call w t (val silent w t) x ≡ T.Silent.z (Fib returns w t x)
      quiet w t x = Call.Each.quiet w t x (Call.answers w t (val silent w t) x)
        (λ p → Static.Interpretation.Product.quiet R S commands (Realize.local-code (A (P w t p)) w)
           (at-family (Model.at-probe R eq w) (A (P w t p)) (D (P w t p))) (x p))

      no-force : ∀ w t x → ¬ Fib returns w t x → ¬ (Section object → Fib returns w t x)
      no-force w t x empty extract = empty (extract silent)

  module Across {X Y i j} (P : Position X) (Q : Position Y) (δ : X → Dim Y)
      (A : Type X i) (D : ∀ a → family (A a) j) where
    A′ : Type Y i
    A′ a = pull-code δ (A a)
    D′ : ∀ a → family (A′ a) j
    D′ a = at-family (λ α → α · δ) (A a) (D a)

    module L = For A D using (code; operation; based)
    module N = For A′ D′ using (code; operation)
    module Step a w = Static.Interpretation.Cubes.Across.AtWorld R S commands eq δ (A a) (D a) w
      using (substitute-call; module Cases)

    rebuild : (λ a → pull-code δ (L.code a)) ≡ N.code
    rebuild = refl

    comparison : V.Comparison δ L.operation N.operation
    V.args comparison a = Reindex.conversion δ (A a)
    V.functions comparison a = Reindex.conversion δ (L.code a)
    V.result comparison a w t = Step.Cases.move-result a w
    V.agrees comparison a w t = Step.substitute-call a w t

    module Run w t = Varying.Interpretation.ChangeOf.AtWorld R I ends shrink Z S commands P Q comparison w t
      using (substitute-call; change-fn; change-arg; module Compare)
    module Pulling = Moving.Cubical.ChangeOf R I ends shrink Z eq P Q L.code δ
      using (conversion; module WithCommon; module Jointly; module Tubes)
    module Class = Moving.Cubical.CodesAt R I ends shrink Z eq P Q δ (i ⊔ j) using (stable)
    code-change = Class.stable L.code
    open Pulling public using (conversion; module WithCommon; module Tubes)
    module Jointly s = Pulling.Jointly (L.based center s)
