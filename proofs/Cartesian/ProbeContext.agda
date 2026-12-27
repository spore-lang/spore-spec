{-# OPTIONS --safe --without-K #-}

-- Contexts need not be types. A telescope can be extended by
-- another pure family without requiring that its total space
-- already has a filling operation.
module Cartesian.ProbeContext where

open import Foundation
open import Cartesian.Faces using (Dim; _·_; var)
open import Cartesian.Container using (IsSet)
open import Cartesian.ProbeTypes using (Code; Hom; Value; family; pi; module Model)
open import Cartesian.ProbeFamily using (at-code; at-family)
open import Cartesian.ProbeArrow using (module Interpretation)
open import Cartesian.ProbeLines using (Finite; equal)
open import Cartesian.FibrantProbe using (module Theory)
open import Cartesian.Higher using (Iso; iso)
open import Cartesian.Singular using (module Orders)
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules)

private
  variable
    J X Y : Set
    h i j n : Level

extend : (Γ : Code J h) → family Γ i → Code J (h ⊔ i)
extend (G , W) (A , H) = Σ G A , λ α p → Σ (W α (fst p)) λ u → H α (fst p) u (snd p)

Section : (Γ : Code J h) → family Γ i → Set (h ⊔ i)
Section (G , W) (A , H) = Σ ((z : G) → A z) λ a → ∀ α z u → H α z u (a z)

module Pair {J h i} (Γ : Code J h) (A : family Γ i) where
  project : Hom (extend Γ A) Γ
  project = fst , λ α z u → fst u

  -- The full value of this substitution is a pair of a
  -- context value and an actual, dependent argument.
  rows : Iso (Value (extend Γ A)) (Σ (Value Γ) λ p → Value
    (fst A (fst p) , λ α → snd A α (fst p) (snd p α)))
  rows = iso
    (λ ((z , x) , f) → (z , (λ α → fst (f α))) , x , (λ α → snd (f α)))
    (λ ((z , u) , x , v) → (z , x) , λ α → u α , v α)
    (λ _ → refl) (λ _ → refl)

  module Result {j} (D : family (extend Γ A) j) where
    product : family Γ (i ⊔ j)
    product = (λ z → ∀ x → fst D (z , x)) , λ α z u f → ∀ x y → snd D α (z , x) (u , y) (f x)

    abstracts : Iso (Section (extend Γ A) D) (Section Γ product)
    abstracts = iso
      (λ (g , v) → (λ z x → g (z , x)) , λ α z u x y → v α (z , x) (u , y))
      (λ (f , w) → (λ p → f (fst p) (snd p)) , λ α p q → w α (fst p) (fst q) (snd p) (snd q))
      (λ _ → refl) (λ _ → refl)

    module Higher = Orders abstracts

  module Runtime {j} (D : family (extend Γ A) j) (R : Rules)
                 (S : Signature) (s : IsSet (Command S)) where
    open Interpretation R S s using (protected)
    body = protected (extend Γ A) D
    open Result body public renaming (product to arrow; abstracts to abstracts-programs)

module Families (R : Rules) {U} (k : Finite U) where
  open Model R (equal k) using (Env; pull-code)
  open Theory R k using (Admits; module Over)

  Valid : (Γ : Code (Env X) h) → family Γ i → Set (h ⊔ lsuc i)
  Valid Γ A = Over.Displayed Γ A

  module In {X h i} (Γ : Code (Env X) h) (A : family Γ i) where
    module Change {Y n} (δ : X → Dim Y) (Δ : Code (Env Y) n) (f : Hom Δ (pull-code δ Γ)) where
      -- Both the variable part and the name part can change.
      pull : family Δ i
      pull = (fst A ∘ fst f) , λ ρ z u → snd A (ρ · δ) (fst f z) (snd f ρ z u)

      valid : Valid Γ A → Valid Δ pull
      valid a σ z u = Over.again Γ A δ a σ (fst f z) (λ ρ → snd f (ρ · σ) z (u ρ))

      term : Section Γ A → Section Δ pull
      term (t , v) = (λ z → t (fst f z)) , λ ρ z u → v (ρ · δ) (fst f z) (snd f ρ z u)

      lift : Hom (extend Δ pull) (pull-code δ (extend Γ A))
      lift = (λ p → fst f (fst p) , snd p) , λ ρ p q → snd f ρ (fst p) (fst q) , snd q

    module Given {j} (D : family (extend Γ A) j) (a : Valid Γ A) (d : Valid (extend Γ A) D) where
      open Pair.Result Γ A D using (product)
      module Under {V} (δ : X → Dim V) (z : fst Γ) (u : ∀ ρ → snd Γ (ρ · δ) z) where
        A′ = Over.result Γ A (λ ρ → ρ · δ) z u
        D′ : family A′ j
        D′ = (λ x → fst D (z , x)) , λ ρ x y → snd D (ρ · δ) (z , x) (u ρ , y)

        valid : Valid A′ D′
        valid σ x g = Over.again (extend Γ A) D δ d σ (z , x) (λ ρ → u (ρ · σ) , g ρ)
        module Form = Over.Given A′ D′ (a δ z u) valid using (pure; module Runtime)

      pure : Valid Γ product
      pure δ z u = Under.Form.pure δ z u

      module Runtime (S : Signature) (s : IsSet (Command S)) where
        open Pair.Runtime Γ A D R S s public using (arrow; abstracts-programs)
        valid : Valid Γ arrow
        valid δ z u = Under.Form.Runtime.protected δ z u S s

  module ChangeProduct {X Y h i j n} (δ : X → Dim Y) (Γ : Code (Env X) h)
                       (Δ : Code (Env Y) n) (f : Hom Δ (pull-code δ Γ))
                       (A : family Γ i) (D : family (extend Γ A) j) where
    module Arg = In.Change Γ A δ Δ f using (pull; lift)
    module Return = In.Change (extend Γ A) D δ (extend Δ Arg.pull) Arg.lift using (pull)
    module Old = Pair.Result Γ A D using (product)
    module New = Pair.Result Δ Arg.pull Return.pull using (product)

    pure : In.Change.pull Γ Old.product δ Δ f ≡ New.product
    pure = refl

    module Runtime (S : Signature) (s : IsSet (Command S)) where
      module L = Pair.Runtime Γ A D R S s using (arrow; body; abstracts-programs)
      module N = Pair.Runtime Δ Arg.pull Return.pull R S s using (arrow; body; abstracts-programs)
      module Body = In.Change (extend Γ A) L.body δ (extend Δ Arg.pull) Arg.lift using (pull; term)
      module Product = In.Change Γ L.arrow δ Δ f using (pull; term)
      rebuild : Product.pull ≡ N.arrow
      rebuild = refl
      body : Body.pull ≡ N.body
      body = refl
      open Cartesian.Higher using (encode; decode)
      abstraction : ∀ x → Product.term (encode L.abstracts-programs x) ≡
        encode N.abstracts-programs (Body.term x)
      abstraction x = refl
      application : ∀ g → Body.term (decode L.abstracts-programs g) ≡
        decode N.abstracts-programs (Product.term g)
      application g = refl
