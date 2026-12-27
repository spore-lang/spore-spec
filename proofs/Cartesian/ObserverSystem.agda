{-# OPTIONS --safe --without-K --two-level #-}

-- A certificate contains syntax for the sides of every hcom.
-- The only consistency check concerns the *labels* on overlaps.
-- No denotations, equations between values or proofs of purity
-- preservation are accepted as extra arguments to the observer.
module Cartesian.ObserverSystem where

open import Foundation hiding (cast)
open import Agda.Primitive using (SSetω)
open import Purity.Lattice using (pure)
open import Cartesian.ObserverSyntax using (line; module Language)
open import Cartesian.ObserverComposition using (stop; more; module LanguageAt)
import Cartesian.ObserverComposition as H
import Cartesian.ObserverModel as Sem
open import Cartesian.CheckSystem using (Cover; Compatible; module Outcome; module Check)
open import Cartesian.PathSystem using (module Based)
open import Cartesian.Paired using (Value; left; L; l) renaming (first to lhs)
open import Cartesian.Pointed using (El; specialize)
open import Cartesian.PointedEquality using (module Lines)
open import Cartesian.OpenProducts using (evaluate)
open import Cartesian.Container using (IsSet)
open import Cartesian.PointedGlue using (Univalence)
open import Cartesian.Decision using (Decide)
open import Cartesian.Faces using (Dim; end; Cof)
open import Task.Tree using (Command; Signature)
open import PathRules using (Rules)

module Syntax (S : Signature) (X : Set) where
  open Language S
  open LanguageAt S X
  -- A finite table of actual path terms. Index the leaves by a
  -- sum of units so all occurrences of a label share its term.
  data Paths {g i} {Γ : Ctx g} {A : Ty Γ i} (a : Tm Γ pure A) : Set → SSetω where
    entry : {b : Tm Γ pure A} → Tm Γ pure (Eq line a b) → Paths a ⊤
    fork : ∀ {I J} → Paths a I → Paths a J → Paths a (I ⊎ J)

  private
    sum-eq : ∀ {I J : Set} → Decide I → Decide J → Decide (I ⊎ J)
    sum-eq f g (inl x) (inl y) with f x y
    ... | yes p = yes (cong inl p)
    ... | no n = no (λ p → n (cong (λ { (inl z) → z ; (inr _) → x }) p))
    sum-eq f g (inl _) (inr _) = no (λ ())
    sum-eq f g (inr _) (inl _) = no (λ ())
    sum-eq f g (inr x) (inr y) with g x y
    ... | yes p = yes (cong inr p)
    ... | no n = no (λ p → n (cong (λ { (inl _) → x ; (inr z) → z }) p))

    equal : ∀ {a : Tm Γ pure A} {I} → Paths a I → Decide I
    equal (entry _) _ _ = yes refl
    equal (fork f g) = sum-eq (equal f) (equal g)

  check : ∀ {a : Tm Γ pure A} {I φ} → Decide X → Paths a I → (c : Cover X I φ) → Outcome.Result c
  check dx entries = Check.decide dx (equal entries)

  data Sides {Y : Set} : ∀ {g} {Γ : Ctx g} → Program Y Γ → SSetω where
    done : ∀ {a : Tm Γ pure (atom Y)} → Sides (finish a)
    supply : ∀ {t : Dim X} {φ : Cof X} {a : Tm Γ pure A} {k : Program Y (Γ ▻ A)} →
      {Label : Set} (c : Cover X Label φ) → Compatible c →
      Paths a Label → Sides k → Sides (let-hcom A a (end false) t φ k)

module For (M : Rules) (S : Signature) (s : IsSet (Command S))
    {X V : Set} (eq : Decide V) (u : ∀ {i} → Univalence i) where
  open Language S hiding (El)
  open LanguageAt S X
  open Syntax S X
  open Sem.For M S s (X → Dim V) V u using (Env; ty; term)
  module O = H.For M S s {X} eq u using (Inputs; run; module Stage; module Observe)

  module Step {g i} {Γ : Ctx g} (A : Ty Γ i) (a : Tm Γ pure A) (t : Dim X)
              {φ : Cof X} {Label : Set} (c : Cover X Label φ) (ok : Compatible c)
              (entries : Paths a Label)
              (γ : El (left (Env Γ))) where
    module Stage = O.Stage A a (end false) t φ γ using (next; module Op)
    private
      interpret : ∀ {j} {T : Ty Γ j} → Tm Γ pure T → El (specialize (left (Env Γ)) (L (ty T)) γ)
      interpret {T = T} z = evaluate (left (Env Γ)) (L (ty T)) (l (term z)) γ
      T = specialize (left (Env Γ)) (L (ty A)) γ
      lookup : ∀ {I} → Paths a I → I → Σ (El T) λ z → El (Lines.Path V T (interpret a) z)
      lookup (entry {b} p) tt = interpret b , interpret p
      lookup (fork f g) (inl x) = lookup f x
      lookup (fork f g) (inr y) = lookup g y
    module Fill = Based M eq c ok T (interpret a) (fst ∘ lookup entries) (λ l → snd (lookup entries l))
      using (walls; value; initial; arrives; applied; module Full)
    walls : Stage.Op.Walls
    walls = Fill.walls
    computes : ∀ r → Stage.Op.result walls r ≡ Fill.value r
    computes r = refl
    next = Stage.next walls

  inputs : ∀ {Y} {k : Program Y Γ} → Sides k → ∀ γ → O.Inputs k γ
  inputs done γ = stop
  inputs (supply {t = t} {a = a} c ok entries tail) γ =
    more (Step.walls _ a t c ok entries γ) (inputs tail (Step.next _ a t c ok entries γ))

  run : ∀ {Y} (k : Program Y Γ) → Sides k → El (left (Env Γ)) → Y
  run k w γ = O.run k γ (inputs w γ)

  module Observe {g i j} {Γ : Ctx g} (A : Ty Γ i) (B : Ty (Γ ▻ A) j) (γ : Value (Env Γ)) where
    open O.Observe A B γ using (Context; ctx; module F) renaming (independent to sound)
    independent : ∀ {Y} (k : Program Y Context) (w : Sides k) (a b : El (left F.C)) →
      run k w (lhs (ctx a)) ≡ run k w (lhs (ctx b))
    independent k w a b = sound k a b (inputs w (lhs (ctx a))) (inputs w (lhs (ctx b)))
