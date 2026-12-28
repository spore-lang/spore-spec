{-# OPTIONS --safe --without-K --two-level #-}

-- A source hcom at B(x) with cap f(x). Each branch is typed in
-- its *own* fibre B(a). Only on that branch does x have to reduce
-- to a. Nothing requires the branch to be a section over all A.
module Cartesian.SourceFibre where

open import Foundation hiding (cast)
open import Agda.Primitive using (SSetω)
open import Purity.Lattice using (pure)
open import Task.Tree using (Signature; Command)
open import Cartesian.Faces using (Dim; Cof; _+ᵈ_; either; const; surface; merge; Active; restrict; act-dim; var; _·_)
open import Cartesian.Decision using (Decide)
open import Cartesian.CheckSystem using (Cover; vacant; one; union; pick)
open import Cartesian.SideTerms using (Symbols; module Syntax)
open import Cartesian.SideSyntax using (module Source)
open import Cartesian.ObserverSyntax using (module Language; line)
import Cartesian.ObserverModel as Sem
import Cartesian.SideInterpretation as I
import Cartesian.FibreRules as R
import Cartesian.FibreFill as Filling
import Cartesian.FibreSection as Sections
open import Cartesian.SideModel using (slice)
import Cartesian.Pointed as P
open import Cartesian.OpenProducts using (module Scope)
open import Cartesian.Paired using (left; L)
open import Cartesian.PointedGlue using (Univalence)
open import Cartesian.Container using (IsSet)
open import PathRules using (Rules)

module SyntaxOf (S : Signature) {K T C U Labels level g j} {Γ : Language.Ctx S g}
    (D : Source.Scope S K level Γ) (index : Labels → Symbols.Vertex K T) (root : Symbols.Vertex C U)
    (B : Language.Ty S (Language._▻_ Γ (Source.Scope.type D T)) j)
    (f : Language.Tm S Γ pure (Language.Arr pure (Source.Scope.type D T) B)) where
  open Language S hiding (B; Γ; j; U)
  open Source.In S K level D using (Expr; normal; type; reference) renaming (value to declared)
  open Symbols C using (Vertex; Edge; Op; ends)
  module Local = Source S C (λ _ → j) using (Scope; module Scope; module In)
  module RulesAt = R.Over {K} {T} {C} {U} index root
  private
    variable
      X : Set
      φ : Cof X

  at-index = λ k → B [ single (declared (index k)) ]

  record Chart (k : Labels) : SSetω where
    field
      val : ∀ {W} → Vertex W → Tm Γ pure (at-index k)
      path : ∀ {W} (e : Edge W) → Tm Γ pure (Eq line (val (ends e false)) (val (ends e true)))
      op : ∀ {W} → Op W → Tm Γ pure (maps (at-index k) (maps (at-index k) (at-index k)))
      start : app f (declared (index k)) ≃ val root

    scope : Local.Scope Γ
    Local.Scope.type scope _ = at-index k
    Local.Scope.value scope = val
    Local.Scope.path scope = path
    Local.Scope.op scope = op

  module In (tables : ∀ k → Chart k) where
    module LocalTerm k = Local.In (Chart.scope (tables k)) using (Expr; normal)
    data Sides (X : Set) : Cof X → SSetω where
      empty : Sides X (surface (const false))
      on : ∀ {φ} (k : Labels) → LocalTerm.Expr k (⊤ +ᵈ X) U → Sides X φ
      add : ∀ {φ ψ} → Sides X φ → Sides X ψ → Sides X (either φ ψ)

    compile : Sides X φ → Cover X (RulesAt.Row X) φ
    compile empty = vacant
    compile (on k e) = one (k , LocalTerm.normal k e)
    compile (add b c) = union (compile b) (compile c)

    module AtIndex {X φ} (x : Expr X T) (r : Dim X) (w : Sides X φ) where
      module Check = RulesAt.Box (normal x) r
      open Check.Outcome (compile w) public
      decide : Decide Labels → Decide X → Result
      decide dl dx = Check.decide dl dx (compile w)
      Valid = Check.Compatible (compile w)
      rejects : ∀ h → ¬ Pass h → ¬ Valid
      rejects h no-pass = Check.reject (compile w) (failure h no-pass)

      result = Sum (type T) B
      base : Tm Γ pure result
      base = pack {B = B} (reference x) (app f (reference x))

    module N = Syntax C using (specialize-line)
    module Model (M : Rules) (s : IsSet (Command S)) (J : Set) {V} (dv : Decide V)
        (u : ∀ {k} → Univalence k) (γ : P.El (left (Sem.For.Env M S s J V u Γ))) where
      module Eval = I.For.Coefficients M S s J V u D γ
        using (model; TmType; eval; convert-term; shared; direct; preserves; section; correct; module R)
      module Branch k = I.For.Coefficients M S s J V u (Chart.scope (tables k)) γ using (direct; preserves; module Along; module R)
      open Sem.For M S s J V u using (Env; ty)
      family = Scope.Over.at-env (left (Env Γ)) (L (ty (type T))) (L (ty B)) γ
      module F = Filling.Over M {K} {T} {C} {U} index root dv Eval.model family (Eval.eval f)
      chart : ∀ k → F.Table k
      F.Table.val (chart k) v = Eval.eval (Chart.val (tables k) v)
      F.Table.path (chart k) e = Eval.eval (Chart.path (tables k) e)
      F.Table.op (chart k) o = Eval.eval (Chart.op (tables k) o)
      F.Table.start (chart k) = Eval.convert-term (Chart.start (tables k))
      module Build = F.Use chart using (module At; module Run; module Recompute)

      read : (w : Sides X φ) → ∀ α (σ : X → Dim V) (p : Active φ σ) → Dim V →
        Build.At.Fibre α (Build.At.here α (fst (pick (compile w) σ p)))
      read empty _ _ ()
      read (on k e) α σ _ t = Branch.direct k e α (merge (λ _ → t) σ)
      read (add b c) α σ (inl p) t = read b α σ p t
      read (add b c) α σ (inr q) t = read c α σ q t

      preserves : (w : Sides X φ) → ∀ α σ p t → read w α σ p t ≡
        Build.At.raw α (RulesAt.move σ (pick (compile w) σ p)) t
      preserves empty _ _ ()
      preserves (on k e) α σ p t = trans (Branch.preserves k e α _)
        (cong (F.Use.Chart.render chart k α) (sym (N.specialize-line σ t (LocalTerm.normal k e))))
      preserves (add b c) α σ (inl p) t = preserves b α σ p t
      preserves (add b c) α σ (inr q) t = preserves c α σ q t

      module Fill {X φ} (σ : J → X → Dim V) (x : Expr X T) (r : Dim X) (w : Sides X φ)
          (ok : AtIndex.Valid x r w) where
        open AtIndex x r w using (result; base)
        module Box = Build.Run σ (normal x) r (compile w) ok
          using (result; value; base; fill; initial; path; applied)
        filled : Dim X → P.El (Eval.TmType result)
        filled = Box.result
        shared : ∀ t → fst (filled t) ≡ fst (Eval.eval base)
        shared t = cong (λ y → y , fst (Eval.eval f) y) (Eval.shared x)

        -- State the rule at the original argument, before compilation.
        -- An equality of indices changes the entire dependent value.
        argument = Eval.section σ x
        answer : Dim X → F.Result argument
        answer t = subst F.Result (sym (Eval.correct σ x)) (Box.value t)
        original : ∀ t → filled t ≡ F.pack argument (answer t)
        original t = F.packed (sym (Eval.correct σ x)) {x = Box.value t} refl

        at-cap : answer r ≡ F.cap argument
        at-cap = trans (cong (subst F.Result (sym (Eval.correct σ x))) Box.initial)
          (natural (sym (Eval.correct σ x)))
          where
            natural : ∀ {a b} (e : a ≡ b) → subst F.Result e (F.cap a) ≡ F.cap b
            natural refl = refl

        module Probe (α : J) where
          open Build.At α using (Fibre)
          call-at : ∀ y → Fibre y
          call-at (y , a) = fst (Eval.eval f) y , snd (Eval.eval f) α y a
          reduce-index : Box.base α ≡ Eval.direct x α (σ α)
          reduce-index = trans (Eval.R.computes (normal x) α (σ α)) (sym (Eval.preserves x α (σ α)))

          observed : Dim V → Fibre (Box.base α)
          observed t = fst (call-at (Box.base α)) , Box.fill α t
          initial : subst Fibre reduce-index (observed (Cartesian.Faces.act-dim (σ α) r)) ≡
                    call-at (Eval.direct x α (σ α))
          initial = trans (cong (subst Fibre reduce-index)
            (cong (slice (P.specialize F.carrier family (fst (Eval.R.realize σ (normal x)))) α) Box.initial))
            (natural reduce-index)
            where
              natural : ∀ {y z} (e : y ≡ z) → subst Fibre e (call-at y) ≡ call-at z
              natural refl = refl

          direct : Dim V → Active φ (σ α) → Fibre (Box.base α)
          direct t p = subst Fibre (sym (Box.path α p)) (read w α (σ α) p t)
          applied : ∀ t p → observed t ≡ direct t p
          applied t p = trans (Box.applied α t p)
            (cong (subst Fibre (sym (Box.path α p))) (sym (preserves w α (σ α) p t)))
          compatible : ∀ t p q → direct t p ≡ direct t q
          compatible t p q = trans (sym (applied t p)) (applied t q)

      module Along {X Y} (σ : J → Y → Dim V) (δ : X → Dim Y) where
        row : ∀ {φ} (w : Sides X φ) → Active (restrict δ φ) var → RulesAt.Row Y
        row w = pick (RulesAt.Change.shift δ (compile w)) var

        value : ∀ {φ} (w : Sides X φ) (p : Active (restrict δ φ) var) → Dim X →
          P.El (F.local (fst (row w p)))
        value empty ()
        value (on k e) p t = Branch.Along.wall k σ δ t e
        value (add b c) (inl p) = value b p
        value (add b c) (inr q) = value c q

        chosen : ∀ {φ} (w : Sides X φ) p t → value w p t ≡
          fst (Branch.R.realize (fst (row w p)) σ (Syntax.at C (act-dim δ t) (snd (row w p))))
        chosen empty ()
        chosen (on k e) p t = Branch.Along.computes k σ δ t e
        chosen (add b c) (inl p) t = chosen b p t
        chosen (add b c) (inr q) t = chosen c q t

      module Restricted {X Y φ} (σ : J → Y → Dim V) (δ : X → Dim Y)
          (x : Expr X T) (r : Dim X) (w : Sides X φ) (ok : AtIndex.Valid x r w)
          (p : Active (restrict δ φ) var) where
        module Rule = Sections.Over.After M {K} {T} {C} {U} index root dv Eval.model family (Eval.eval f)
          chart σ δ (normal x) r (compile w) ok p
        module Actual = Fill (λ α → σ α · δ) x r w ok
        vertex = Eval.eval (declared (index (fst (Along.row σ δ w p))))
        -- First reduce the original argument, then specialize it,
        -- then use the equation checked under this guard.
        reduce = Eval.correct (λ α → σ α · δ) x
        index-path : Actual.argument ≡ vertex
        index-path = trans reduce Rule.index-path
        along : ∀ t → subst F.Result index-path (Actual.answer t) ≡ Along.value σ δ w p t
        along t = F.compose reduce Rule.index-path {x = Actual.answer t}
          (undo reduce (Actual.Box.value t)) (trans (Rule.along t) (sym (Along.chosen σ δ w p t)))
          where
            undo : ∀ {a b} (e : a ≡ b) y → subst F.Result e (subst F.Result (sym e) y) ≡ y
            undo refl _ = refl

        whole : ∀ t → Actual.filled t ≡ F.pack vertex (Along.value σ δ w p t)
        whole t = trans (Actual.original t) (F.packed index-path {x = Actual.answer t} (along t))
