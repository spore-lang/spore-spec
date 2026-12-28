{-# OPTIONS --safe --without-K --two-level #-}

-- A sequence of source boxes in a dependent observing context.
-- The cap itself may involve projections at ambient dimensions.
module Cartesian.ObserverSides where

open import Foundation hiding (cast)
open import Agda.Primitive using (SSetω)
open import Task.Tree using (Signature; Command)
open import Purity.Lattice using (pure)
open import Cartesian.Faces using (Dim; Cof)
open import Cartesian.Decision using (Decide)
open import Cartesian.SideTerms using (Symbols)
open import Cartesian.SideSyntax using (module Source)
open import Cartesian.ObserverSyntax using (module Language)
import Cartesian.ObserverModel as Sem
import Cartesian.ObserverComposition as H
import Cartesian.SideInterpretation as I
import Cartesian.SourceFibre as Local
open import Cartesian.Paired using (left; L; l; r; Value; holds; together; at; preserves; relates; fibre)
  renaming (first to lhs; second to rhs)
open import Cartesian.PairedEquality using (join)
open import Cartesian.Pointed using (El)
open import Cartesian.OpenProducts using (module Scope)
open import Cartesian.PointedGlue using (Univalence)
open import Cartesian.Container using (IsSet)
open import PathRules using (Rules)

module Syntax (S : Signature) (X : Set) where
  open Language S

  record Box {g} (Γ : Ctx g) : SSetω where
    field
      {K} : Symbols
      {level} : Symbols.Sort K → Level
      declarations : Source.Scope S K level Γ
      carrier : Symbols.Sort K
      start target : Dim X
      {guard} : Cof X
    open Source.In S K level declarations using (Expr; Sides; module Check; type; reference)
    field
      cap : Expr X carrier
      sides : Sides X carrier guard
      checked : Check.Valid start cap sides
    result = type carrier
    base = reference cap

  record FibreBox {g} (Γ : Ctx g) : SSetω where
    field
      {K C} : Symbols
      {level} : Symbols.Sort K → Level
      {T} : Symbols.Sort K
      {W} : Symbols.Sort C
      {Labels} : Set
      {height} : Level
      declarations : Source.Scope S K level Γ
      index : Labels → Symbols.Vertex K T
      root : Symbols.Vertex C W
    open Source.In S K level declarations using (type; Expr)
    field
      family : Ty (Γ ▻ type T) height
      cap : Tm Γ pure (Arr pure (type T) family)
      start target : Dim X
      {guard} : Cof X
      argument : Expr X T
      tables : ∀ k → Local.SyntaxOf.Chart S {K} {T} {C} {W} declarations index root family cap k
    module With = Local.SyntaxOf.In S {K} {T} {C} {W} declarations index root family cap tables
      using (Sides; module AtIndex)
    field
      sides : With.Sides X guard
      checked : With.AtIndex.Valid argument start sides
    open With.AtIndex argument start sides public using (result; base)

  data Step {g} (Γ : Ctx g) : ∀ {i} {A : Ty Γ i} → Tm Γ pure A → SSetω where
    fixed : (b : Box Γ) → Step Γ (Box.base b)
    varying : (b : FibreBox Γ) → Step Γ (FibreBox.base b)

  data Program (Y : Set) : ∀ {g} → Ctx g → SSetω where
    finish : Tm Γ pure (atom Y) → Program Y Γ
    let-hcom : ∀ {base : Tm Γ pure A} → Step Γ base → Program Y (Γ ▻ A) → Program Y Γ

  reference : ∀ {Y} → Program Y Γ → Tm Γ pure (atom Y)
  reference (finish t) = t
  reference (let-hcom {base = t} b k) = cast atom-sub (use (reference k) (single t))

module For (M : Rules) (S : Signature) (s : IsSet (Command S)) {X V : Set} (dv : Decide V)
           (u : ∀ {i} → Univalence i) where
  open Language S hiding (El; fibre)
  open Syntax S X
  J = X → Dim V
  open Sem.For M S s J V u using (Env; ty; term)

  module Fixed {g} {Γ : Ctx g} (b : Box Γ) (γ : El (left (Env Γ))) where
    open Box b
    module Coefficients = I.For.Coefficients M S s J V u declarations γ
      using (shared; module Fill)
    module Fill = Coefficients.Fill dv id start cap sides checked
      using (initial; applied; compatible; module F)
    filled = Fill.F.value target
    shared : fst filled ≡ fst (l (term base)) (fst γ)
    shared = Coefficients.shared cap

  module Varying {g} {Γ : Ctx g} (b : FibreBox Γ) (γ : El (left (Env Γ))) where
    open FibreBox b
    module Fill = Local.SyntaxOf.In.Model.Fill S {K} {T} {C} {W} declarations index root family cap
      tables M s J dv u γ id argument start sides checked using (filled; shared)
    filled = Fill.filled target
    shared = Fill.shared target

  module Execute {g i} {Γ : Ctx g} {A : Ty Γ i} {t : Tm Γ pure A} (γ : El (left (Env Γ))) where
    filled : Step Γ t → El (Cartesian.Pointed.specialize (left (Env Γ)) (L (ty A)) γ)
    filled (fixed b) = Fixed.filled b γ
    filled (varying b) = Varying.filled b γ

    shared : (b : Step Γ t) → fst (filled b) ≡ fst (l (term t)) (fst γ)
    shared (fixed b) = Fixed.shared b γ
    shared (varying b) = Varying.shared b γ

    next : Step Γ t → El (left (Env (Γ ▻ A)))
    next b = Scope.pair (left (Env Γ)) (L (ty A)) γ (filled b)

  run : ∀ {Y} → Program Y Γ → El (left (Env Γ)) → Y
  run (finish t) γ = fst (l (term t)) (fst γ)
  run (let-hcom b k) γ = run k (Execute.next γ b)

  sound : ∀ {Y} (k : Program Y Γ) (γ : Value (Env Γ)) →
          run k (lhs γ) ≡ fst (r (term (reference k))) (fst (rhs γ))
  sound (finish t) γ = preserves (term t) _ _ (holds γ)
  sound {Γ = Γ} (let-hcom {A = A} {base = t} b k) γ =
    sound k (join (Env Γ) T γ (together (Execute.filled (lhs γ) b) (rhs v) related))
    where
      T = ty A
      v = at (Env Γ) T (term t) γ
      related = subst (λ x → relates (fibre (Env Γ) T γ) x (fst (rhs v)))
        (sym (Execute.shared (lhs γ) b)) (holds v)

  module Observe {g i j} {Γ : Ctx g} (A : Ty Γ i) (B : Ty (Γ ▻ A) j) (γ : Value (Env Γ)) where
    open H.For.Observe M S s {X} dv u A B γ using (Context; ctx; module F)
    independent : ∀ {Y} (k : Program Y Context) (a b : El (left F.C)) →
      run k (lhs (ctx a)) ≡ run k (lhs (ctx b))
    independent k a b = trans (sound k (ctx a)) (sym (sound k (ctx b)))
