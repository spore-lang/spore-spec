{-# OPTIONS --safe --without-K #-}

-- The same coherent open box may be evaluated before or after
-- the rules of the protected computation calculus. In particular
-- retaining a dependent input uses its actual local mark.
module Cartesian.ProgramFill where

open import Foundation
open import Cartesian.Pointed using (Type; Family; pull; sum; module Runtime)
open import Cartesian.Faces using (Dim; Cof)
open import Cartesian.OpenProducts using (module Scope)
open import Cartesian.OpenMap using (module Sections; module Binary)
open import Cartesian.ProbeTypes using (module Model)
open import Cartesian.Axis using (module Display)
open import Cartesian.Decision using (Decide)
open import Cartesian.Container using (IsSet)
open import Cartesian.ProtectedTerms using (module Effect)
open import Cartesian.Grafting using (module Build)
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules)

module RulesAt (M : Rules) {V} (eq : Decide V) {X h i}
    (Γ : Type (Model.Env M eq X) h) (A : Family (pull {V = Display.Place M eq X} fst Γ) i)
    (S : Signature) (s : IsSet (Command S)) where
  Γ⁺ = pull {V = Display.Place M eq X} fst Γ
  open Runtime M S s using (protected)
  open Build M S s using (pure; graft)
  open Effect M S s using (unit; module Over)
  module Return = Sections M eq Γ A (protected Γ⁺ A) (λ _ → pure)
    (λ _ _ _ _ u _ → u) (λ _ _ _ _ → refl) using (module F; module Given)

  module Immediate (r : Dim X) (φ : Cof X) (a : Return.F.AtDim r) (b : Return.F.Box.Walls r φ a) where
    module Result = Return.Given r φ a b using (computes; result; walls)
    computes : unit Γ⁺ A (Return.F.Box.fill r φ a b) ≡ Result.result
    computes = Result.computes

  module Then {j} (B : Family Γ⁺ j) where
    open Over.Then Γ⁺ A B using (seq; module K; marks)
    module Both = Binary M eq Γ (protected Γ⁺ A) K.arrow (protected Γ⁺ B) (λ _ → graft)
      marks (λ _ _ _ _ _ → refl) using (AtDim; module Box; module Given)
    module Fill (r : Dim X) (φ : Cof X) (a : Both.AtDim r) (b : Both.Box.Walls r φ a) where
      open Both.Given r φ a b using (module First; module Second; module Result)
      computes : seq First.result Second.result ≡ Result.result
      computes = Both.Given.computes r φ a b

  module Dependent {j} (D : Family (sum Γ⁺ A) j) where
    open Over.Dependent Γ⁺ A D using (result; module K; module Pure; module B; accepts-pure; save; retain; label)
    module Up = Sections M eq Γ Pure.Π K.arrow (λ _ f x → pure (f x))
      (λ _ _ _ _ u x y _ → u x y) (λ _ _ _ _ → refl) using (module F; module Given)
    module Promote (r : Dim X) (φ : Cof X) (a : Up.F.AtDim r) (b : Up.F.Box.Walls r φ a) where
      module Result = Up.Given r φ a b using (computes; result; walls)
      computes : accepts-pure (Up.F.Box.fill r φ a b) ≡ Result.result
      computes = Result.computes

    module Both = Binary M eq Γ (protected Γ⁺ A) K.arrow (protected Γ⁺ result)
      (λ z a k → graft a (retain z k))
      (λ α z u a k b v → B.marks α z u a (retain z k) b (label α z u k v))
      (λ _ _ _ _ _ → refl) using (AtDim; module Box; module Given)
    module Save (r : Dim X) (φ : Cof X) (a : Both.AtDim r) (b : Both.Box.Walls r φ a) where
      open Both.Given r φ a b using (module First; module Second; module Result)
      computes : save First.result Second.result ≡ Result.result
      computes = Both.Given.computes r φ a b
