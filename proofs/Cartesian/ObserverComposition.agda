{-# OPTIONS --safe --without-K --two-level #-}

-- Homogeneous composition in an observing context. Choices of
-- walls are inputs to a run, with no relational hypothesis on
-- them. Each choice may depend on the preceding actual fills.
module Cartesian.ObserverComposition where

open import Foundation hiding (cast)
open import Agda.Primitive using (SSetω)
open import Purity.Lattice using (pure; runtime)
open import Cartesian.ObserverSyntax using (module Language)
open import Cartesian.Decision using (Decide)
open import Cartesian.Faces using (Dim; Cof)
import Cartesian.FixedTerms as Fixed
open import Cartesian.Paired using (left; right; Value; L; R; l; r; holds; together; at; preserves)
  renaming (first to lhs; second to rhs)
open import Cartesian.PairedEquality using (join)
open import Cartesian.OpenProducts using (module Scope)
open import Cartesian.Container using (IsSet)
open import Cartesian.PointedGlue using (Univalence)
import Cartesian.Pointed as P
import Cartesian.Observers as O
import Cartesian.ObserverModel as Sem
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules)

module LanguageAt (S : Signature) (X : Set) where
  open Language S
  data Program (Y : Set) : ∀ {g} → Ctx g → SSetω where
    finish : Tm Γ pure (atom Y) → Program Y Γ
    let-hcom : (A : Ty Γ i) → Tm Γ pure A → Dim X → Dim X → Cof X →
               Program Y (Γ ▻ A) → Program Y Γ

  -- A reference observation, not an equation on filled values.
  reference : ∀ {Y} → Program Y Γ → Tm Γ pure (atom Y)
  reference (finish k) = k
  reference (let-hcom A a _ _ _ k) = cast atom-sub (use (reference k) (single a))

data End : Setω where
  stop : End

record Choices {i} (A : Set i) (B : A → Setω) : Setω where
  constructor more
  field
    head : A
    rest : B head
open Choices

module For (M : Rules) (S : Signature) (s : IsSet (Command S))
    {X V : Set} (eq : Decide V) (u : ∀ {i} → Univalence i) where
  open Language S
  open LanguageAt S X
  J = X → Dim V
  open Sem.For M S s J V u using (Env; ty; term)

  module Stage {g i} {Γ : Ctx g} (A : Ty Γ i) (a : Tm Γ pure A) (start target : Dim X)
               (φ : Cof X) (γ : P.El (left (Env Γ))) where
    module Op = Fixed.For.Context.Source.AtEnv M eq (left (Env Γ)) (L (ty A))
      start φ (l (term a)) γ using (constant; result) renaming (Choices to Walls; module Local to Part)
    next : Op.Walls → P.El (left (Env (Γ ▻ A)))
    next w = Scope.pair (left (Env Γ)) (L (ty A)) γ (Op.result w target)

  Inputs : ∀ {Y} → Program Y Γ → P.El (left (Env Γ)) → Setω
  Inputs (finish _) γ = End
  Inputs (let-hcom A a d e φ k) γ = Choices (Stage.Op.Walls A a d e φ γ)
    (λ w → Inputs k (Stage.next A a d e φ γ w))

  defaults : ∀ {Y} (k : Program Y Γ) γ → Inputs k γ
  defaults (finish _) γ = stop
  defaults (let-hcom A a d e φ k) γ = more w (defaults k (Stage.next A a d e φ γ w))
    where w = Stage.Op.constant A a d e φ γ

  run : ∀ {Y} (k : Program Y Γ) γ → Inputs k γ → Y
  run (finish a) γ _ = fst (l (term a)) (fst γ)
  run (let-hcom A a d e φ k) γ w = run k (Stage.next A a d e φ γ (head w)) (rest w)

  -- Only the left run is supplied with walls. At each step its
  -- actual output is paired with the cap on the right. The tail
  -- can use the filled value in its types as well as its terms.
  sound : ∀ {Y} (k : Program Y Γ) (γ : Value (Env Γ)) w →
    run k (lhs γ) w ≡ fst (r (term (reference k))) (fst (rhs γ))
  sound (finish a) γ w = preserves (term a) _ _ (holds γ)
  sound {Γ = Γ} (let-hcom A a d e φ k) γ w =
    sound k (join (Env Γ) (ty A) γ (together filled (rhs v) (holds v))) (rest w)
    where
      v = at (Env Γ) (ty A) (term a) γ
      filled = Stage.Op.result A a d e φ (lhs γ) (head w) e

  module Observe {g i j} {Γ : Ctx g} (A : Ty Γ i) (B : Ty (Γ ▻ A) j) (γ : Value (Env Γ)) where
    module F = O.For.AtInput M S s J V u A B γ using (Input; Output; C)
    Closure = Arr runtime A B
    Context = Γ ▻ Closure
    ctx : P.El (left F.C) → Value (Env Context)
    ctx a = join (Env Γ) (ty Closure) γ (together a silent (λ _ _ _ → P.star))
      where silent = P.Runtime.With.silent M S s (right F.Input) (R F.Output)

    independent : ∀ {Y} (k : Program Y Context) a b wa wb →
      run k (lhs (ctx a)) wa ≡ run k (lhs (ctx b)) wb
    independent k a b wa wb = trans (sound k (ctx a) wa) (sym (sound k (ctx b) wb))
