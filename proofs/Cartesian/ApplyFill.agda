{-# OPTIONS --safe --without-K #-}

-- The target-argument formula for dependent functions. Derive it
-- for actual arbitrary contexts, then specialize to protected
-- programs, where the equation includes all truncation paths.
module Cartesian.ApplyFill where

open import Foundation
open import Cartesian.Faces using (Dim; act-dim; Cof)
open import Cartesian.Container using (IsSet)
open import Cartesian.Pointed hiding (module Runtime; computes)
import Cartesian.Pointed as P
open import Cartesian.Decision using (Decide)
open import Cartesian.OpenProducts using (Term; evaluate; module Scope)
open import Cartesian.OpenTerms using (module RulesAt)
open import Cartesian.OpenMap using (module Sections)
open import Cartesian.ProbeTypes using (module Model)
open import Cartesian.Axis using (module Display)
open import Cartesian.Higher using (encode)
open import Cartesian.Traces using (module Trees)
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules)

module Domain (R : Rules) {V} (eq : Decide V) {X h i}
    (Γ : Type (Model.Env R eq X) h) (A : Family (pull {V = Display.Place R eq X} fst Γ) i) where
  Γ⁺ = pull {V = Display.Place R eq X} fst Γ
  ΓA = sum Γ⁺ A
  module Arg = RulesAt.Context R eq Γ A using (AtDim; axis; Whole; value; module Empty)

  module Pure {j} (D : Family ΓA j) where
    F = Scope.Over.Π Γ⁺ A D
    module Fn = RulesAt.Context R eq Γ F using (AtDim; Whole; value; module Box)
    at-input : ∀ t → Arg.AtDim t → Family Γ j
    at-input t (x , k) = (λ γ → fst D (γ , x γ)) , λ α γ u →
      snd D (α , act-dim α t) (γ , x γ) (u , k α γ u)
    Answer : ∀ t → Arg.AtDim t → Set (h ⊔ j)
    Answer t x = Term Γ (at-input t x)
    call : ∀ t → Fn.AtDim t → ∀ x → Answer t x
    call t (f , k) (x , u) = (λ γ → f γ (x γ)) , λ α γ v → k α γ v (x γ) (u α γ v)

    module Along (x : Arg.Whole) where
      D′ : Family Γ⁺ j
      D′ = (λ γ → fst D (γ , fst x γ)) , λ p γ u →
        snd D p (γ , fst x γ) (u , snd x p γ u)
      module O = Sections R eq Γ F D′ (λ γ f → f (fst x γ))
        (λ p γ u f k → k (fst x γ) (snd x p γ u)) (λ _ _ _ _ → refl)
        using (act; at; module Given; module G)

      module Given (r : Dim X) (φ : Cof X) (a : Fn.AtDim r) (b : Fn.Box.Walls r φ a) where
        open O.Given r φ a b public using (walls; result; computes)
        projected : ∀ t → call t (Fn.value (Fn.Box.fill r φ a b) t) (Arg.value x t) ≡ O.G.value result t
        projected t = cong (λ u → O.G.value u t) computes

    module AtTarget (r : Dim X) (φ : Cof X) (a : Fn.AtDim r) (b : Fn.Box.Walls r φ a)
                    (t : Dim X) (x : Arg.AtDim t) where
      -- Backwards along A starting at t. This works for a new
      -- input for which no argument in an earlier context exists.
      open Arg.Empty t x using (coe; initial)
      module Step = Along.Given coe r φ a b using (result; projected)
      forward : Answer t (Arg.value coe t)
      forward = Along.O.G.value coe Step.result t
      corrected : Answer t x
      corrected = subst (Answer t) initial forward

      formula : call t (Fn.value (Fn.Box.fill r φ a b) t) x ≡ corrected
      formula = adjust x initial
        where
          adjust : ∀ y (p : Arg.value coe t ≡ y) →
            call t (Fn.value (Fn.Box.fill r φ a b) t) y ≡ subst (Answer t) p forward
          adjust ._ refl = Step.projected t

  module Runtime {j} (D : Family ΓA j) (S : Signature) (s : IsSet (Command S)) where
    open P.Runtime R S s using (protected)
    module F = Pure (protected ΓA D) using (at-input; Answer; module Fn; module AtTarget)
    open Trees R S s using (Program; module T)

    module AtTarget (r : Dim X) (φ : Cof X) (a : F.Fn.AtDim r) (b : F.Fn.Box.Walls r φ a)
                    (t : Dim X) (x : Arg.AtDim t) where
      module Forward = F.AtTarget r φ a b t x using (corrected; formula)
      open Forward public using (corrected)
      Dₜ : Family (sum Γ (Arg.axis t)) j
      Dₜ = fst D , λ α → snd D (α , act-dim α t)

      module Run (γ : El Γ) where
        module G = Scope.Runtime.AtEnv Γ (Arg.axis t) Dₜ R S s γ using (call; module F)
        input = evaluate Γ (Arg.axis t) x γ
        Result = El (specialize (sum Γ (Arg.axis t)) Dₜ (Scope.pair Γ (Arg.axis t) γ input))

        as-program : F.Answer t x → Program Result
        as-program d = encode (G.F.Given.representation input) (evaluate Γ (F.at-input t x) d γ)

        -- No projection from Program to its result is used.
        application : G.call (F.Fn.value (F.Fn.Box.fill r φ a b) t) input ≡ as-program corrected
        application = cong as-program Forward.formula

        observe : ∀ n → T.observe (G.call (F.Fn.value (F.Fn.Box.fill r φ a b) t) input) n ≡
                          T.observe (as-program corrected) n
        observe n = cong (λ p → T.observe p n) application
