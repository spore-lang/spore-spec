{-# OPTIONS --safe --without-K --two-level #-}

-- The map_dependent_path example of dimension-path-values.sp,
-- and a boundary which is typed *only* in the starting fibre.
module Cartesian.BoundaryExamples where

open import Foundation hiding (cast)
open import Purity.Lattice using (pure)
open import Task.Tree using (Signature; Command)
open import Cartesian.Faces using (Dim; Face; at; join; const; var; end; bound; _+ᵈ_; surface)
open import Cartesian.Decision using (Decide; under)
open import Cartesian.BoundaryTerms using (Heads)
open import Cartesian.SourceLoop using (letters)
open import Cartesian.ObserverSyntax using (module Language; line)
open import Cartesian.SideSyntax using (module Source)
import Cartesian.SourceBoundary as Syntax
import Cartesian.SourceClauses as Clauses
import Cartesian.SourceFibre as Local
import Cartesian.PathSystem as Paths
import Cartesian.ObserverSides as Observer
import Cartesian.PointedEquality as Equality
import Cartesian.ObserverModel as Sem
import Cartesian.SideInterpretation as SI
open import Cartesian.SideModel using (slice)
import Cartesian.Pointed as P
open import Cartesian.Paired using (left)
open import Cartesian.PointedGlue using (Univalence)
open import Cartesian.Container using (IsSet)
open import PathRules using (Rules)

single : Decide ⊤
single _ _ = yes refl
dx : Decide (⊤ +ᵈ ⊥)
dx = under (λ ())

functions locals : Heads letters tt
Heads.Dependent functions = ⊤
Heads.Fixed functions = ⊥
Heads.input functions ()
Heads.index functions ()
Heads.dep? functions = single
Heads.fixed? functions ()
Heads.Dependent locals = ⊥
Heads.Fixed locals = ⊤
Heads.input locals _ = tt
Heads.index locals _ = false
Heads.dep? locals ()
Heads.fixed? locals = single

module Example (S : Signature) {g i j} {Γ : Language.Ctx S g} (A : Language.Ty S Γ i)
    (B : Language.Ty S (Language._▻_ Γ A) j) (a b : Language.Tm S Γ pure A)
    (p : Language.Tm S Γ pure (Language.Eq line a b)) where
  open Language S hiding (i; j; A; B; Γ; p; single; app)
  open Source S letters (λ _ → i)
  D : Scope Γ
  Scope.type D _ = A
  Scope.value D v = choose (literal v) b a
  Scope.path D _ = cast (eq-cong (reverse (β-false b a)) (reverse (β-true b a))) p
  Scope.op D ()
  open In D using (leaf; at-path; Expr; path)
  axis : Expr (⊤ +ᵈ ⊥) tt
  axis = at-path false (path false) identical (var (bound tt))
  ends = join (at tt false) (at tt true)

  module Map (f : Tm Γ pure (Arr pure A B)) where
    open Syntax.SyntaxOf S D functions using (Family; module Family)
    F : Family j
    Family.returns F = B
    Family.vary F _ = f
    Family.fixed F ()
    open Syntax.SyntaxOf.In S D functions F using (Raw; app; reduce)
    open Syntax.SyntaxOf.In.Block S D functions F ⊤ ⊥
      using (Walls; on; compile-walls; module R; module CheckAt; module Expand)
    open CheckAt axis using (Well; Introduces; module Checker)
    open Checker dx using (module Result)
    open Expand single using (first; next; done; module Branch)
    open Branch ends using (Rhs; lower)
    -- f(p@i) after specializing the same argument at i=0 and i=1.
    rhs : Rhs
    rhs = first (app tt f identical (leaf false a (reverse (β-false b a))))
      (next (app tt (defined f) (unfold f) (leaf true b (reverse (β-true b a)))) done)
    walls = lower rhs
    body : Raw (⊤ +ᵈ ⊥)
    body = app tt f identical axis
    well : Well (compile-walls walls)
    well = Result.sound (compile-walls walls) tt
    admits : Introduces (compile-walls walls) (reduce body)
    admits = Result.sound (R.more (R.entry {φ = const true} (reduce body)) (compile-walls walls)) tt

    -- Start instead with the single RHS of the source declaration.
    -- It reproduces both specialized rows without asking for them.
    unexpanded : Walls ends
    unexpanded = on body
    module Split = Clauses.For.Check S D functions F ⊤ ⊥ single axis unexpanded
      using (refined; decide; accept; invert; module Given)
    generated : Split.refined ≡ compile-walls walls
    generated = refl
    before : Well (compile-walls unexpanded)
    before = Split.accept (Split.decide dx) tt
    before-intro : Introduces (compile-walls unexpanded) (reduce body)
    before-intro = Split.invert (reduce body) admits

    module Run (M : Rules) (s : IsSet (Command S)) (J : Set) {V} (dv : Decide V)
        (u : ∀ {k} → Univalence k) (γ : P.El (left (Sem.For.Env M S s J V u Γ))) (α : J) where
      module Eval = Syntax.SyntaxOf.In.Model.AtType.OnGuard.CheckedBranch.Apply
        S D functions F M s J dv u γ α axis single ends rhs well {⊥} (λ ())
        using (module Lambda; whnf; active; clause-at; lam; alias)
      module Intro = Eval.Lambda body admits using (β)
      cube = Eval.alias (Eval.lam (reduce body) admits)
      ρ : ⊥ → Dim V
      ρ ()
      module C = SI.For.Coefficients M S s J V u D γ using (eval; TmType)
      at-value : (t : Tm Γ pure A) → _
      at-value t = slice (C.TmType (B [ Language.single t ])) α (C.eval (Language.app f t))
      endpoint₀ : Eval.whnf cube ρ (λ _ → end false) ≡ at-value a
      endpoint₀ = Eval.active cube ρ _ (inl refl)
      endpoint₁ : Eval.whnf cube ρ (λ _ → end true) ≡ at-value b
      endpoint₁ = Eval.clause-at cube ρ _ (there here) (refl , tt)

      module Generated = Split.Given well M s J dv u γ α using (module Full; module Apply; module SourceTerm)
      module Compare = Generated.Full.Apply {⊥} (λ ()) using (whole)
      module Single = Generated.Apply {⊥} (λ ()) using (computes)
      module Before = Generated.SourceTerm.Apply {⊥} (λ ()) using (lam; alias)
      whole = Compare.whole (Before.alias (Before.lam (reduce body) before-intro))
      original₀ = Single.computes cube ρ (λ _ → end false) (inl refl)
      original₁ = Single.computes cube ρ (λ _ → end true) (inr refl)

  -- Given x : B(a) alone we may specify i = 0 => x. Neither
  -- f : (y : A) -> B(y) nor a term of B(b) is assumed.
  module AtStart (x : Tm Γ pure (B [ Language.single a ])) where
    open Syntax.SyntaxOf S D locals using (Family; module Family)
    X₀ = cast (inst B (reverse (β-false b a))) x
    F : Family j
    Family.returns F = B
    Family.vary F ()
    Family.fixed F _ = lam (use X₀ drop)
    open Syntax.SyntaxOf.In S D locals F using (Raw; local)
    open Syntax.SyntaxOf.In.Block S D locals F ⊤ ⊥ using (Walls; on; compile-walls; module CheckAt)
    open CheckAt axis using (Well)
    open Clauses.For.Check S D locals F ⊤ ⊥ single axis using (accept; rejects; failure; decide)
    rhs : Raw (⊤ +ᵈ ⊥)
    rhs = local tt (Family.fixed F tt) identical (leaf false a (reverse (β-false b a)))
    start : Walls (at tt false)
    start = on rhs
    all : Walls (const true)
    all = on rhs
    well : Well (compile-walls start)
    well = accept start (decide start dx) tt
    fails : ¬ Well (compile-walls all)
    fails = rejects all (decide all dx) (λ ())

    -- The second specialization fails. Report it on the single
    -- unsplit source declaration, at the same endpoint.
    both : Walls ends
    both = on rhs
    conflict = failure both (decide both dx) (λ ())
    at-end : fst conflict (bound tt) ≡ end true
    at-end = refl

  -- Fill at B(p@i), with only i = 0 => z.q@z. The input q has
  -- endpoints f(a) and y, with no q at b or any interior point.
  module LeftWall (f : Tm Γ pure (Arr pure A B))
      (y : Tm Γ pure (B [ Language.single a ])) (q : Tm Γ pure (Eq line (Language.app f a) y)) where
    idx : ⊤ → Bool
    idx _ = false
    module L = Local.SyntaxOf S {letters} {tt} {letters} {tt} D idx false B f
      using (Chart; module Chart; module Local)
    -- The table stores a and y under a transparent Boolean choice.
    -- Even the endpoint type must be converted in the derivation.
    e = reverse (β-false b a)
    h = inst B e
    u₀ = Language.app f (Scope.value D false)
    u₁ = cast h y
    chart : ∀ k → L.Chart k
    L.Chart.val (chart k) v = choose (literal v) u₁ u₀
    L.Chart.path (chart k) _ = cast (eq-cong (chain (arg-cong f e) (reverse (β-false u₁ u₀)))
      (reverse (β-true u₁ u₀))) (cast (eq-cast h) q)
    L.Chart.op (chart k) ()
    L.Chart.start (chart k) = reverse (β-false u₁ u₀)
    module T = Local.SyntaxOf.In S {letters} {tt} {letters} {tt} D idx false B f chart
      using (Sides; on; module AtIndex)
    module Side = L.Local.In (L.Chart.scope (chart tt)) using (Expr; at-path; path)

    x : Expr ⊤ tt
    x = at-path false (path false) identical (var tt)
    z : Side.Expr (⊤ +ᵈ ⊤) tt
    z = Side.at-path false (defined (Side.path false)) (unfold _) (var (bound tt))
    guard = surface (at tt false)
    w : T.Sides ⊤ guard
    w = T.on tt z
    all : T.Sides ⊤ (surface (const true))
    all = T.on tt z
    module Good = T.AtIndex x (end false) w using (Valid; accept; decide)
    module Bad = T.AtIndex x (end false) all using (Valid; rejects; decide)
    module Backwards = T.AtIndex x (end true) w using (Valid; rejects; decide)
    ok : Good.Valid
    ok = Good.accept (Good.decide single single) tt
    wrong-fibre : ¬ Bad.Valid
    wrong-fibre = Bad.rejects (Bad.decide single single) (λ ())
    wrong-cap : ¬ Backwards.Valid
    wrong-cap = Backwards.rejects (Backwards.decide single single) (λ ())

    open Observer.Syntax S ⊤ using (FibreBox; module FibreBox; Program; let-hcom; varying)
    box : FibreBox Γ
    FibreBox.K box = letters
    FibreBox.C box = letters
    FibreBox.level box _ = i
    FibreBox.T box = tt
    FibreBox.W box = tt
    FibreBox.Labels box = ⊤
    FibreBox.height box = j
    FibreBox.declarations box = D
    FibreBox.index box = idx
    FibreBox.root box = false
    FibreBox.family box = B
    FibreBox.cap box = f
    FibreBox.start box = end false
    FibreBox.target box = end true
    FibreBox.guard box = guard
    FibreBox.argument box = x
    FibreBox.tables box = chart
    FibreBox.sides box = w
    FibreBox.checked box = ok

    next : ∀ {Y} → Program Y (Γ ▻ Sum A B) → Program Y Γ
    next = let-hcom (varying box)

    module AtLeft (M : Rules) (s : IsSet (Command S)) (J : Set) {V} (dv : Decide V)
        (u : ∀ {k} → Univalence k) (γ : P.El (left (Sem.For.Env M S s J V u Γ))) (α : J) where
      module Read = Local.SyntaxOf.In.Model S {letters} {tt} {letters} {tt} D idx false B f chart M s J dv u γ
        using (module Eval; module F; module Fill; module Restricted)
      open Read.Eval using (eval; TmType)
      module Wall = Read.Fill.Probe (λ _ _ → end false) x (end false) w ok α using (observed; applied)
      fibre₀ = TmType (B [ Language.single a ])
      module Path = Equality.Based.Lines fibre₀ (eval (Language.app f a)) V using (value)
      projects : ∀ t → Wall.observed t ≡ slice fibre₀ α (Path.value (eval y) (eval q) t)
      projects t = Wall.applied t refl
      at-target : Wall.observed (end true) ≡ slice fibre₀ α (eval y)
      at-target = projects (end true)

      left-end : ⊤ → Dim V
      left-end _ = end false
      module Result = Read.Fill (λ _ → left-end) x (end false) w ok using (filled)
      module Active = Read.Restricted (λ _ → var) left-end x (end false) w ok tt using (whole; vertex)
      at-pair : Result.filled (end true) ≡ eval (pack {B = B} a y)
      at-pair = trans (Active.whole (end true)) (cong (Read.F.pack Active.vertex)
        (Paths.Edge.target M V fibre₀ (eval (Language.app f a)) (eval y) (eval q)))
