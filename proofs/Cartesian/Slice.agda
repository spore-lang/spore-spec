{-# OPTIONS --safe --without-K #-}

-- Raw filling of one product and raw filling of a dependent
-- product rule (with arbitrary changes of argument) are different.
-- Test the latter on terminal domains over actual arguments.
module Cartesian.Slice where

open import Foundation
open import Cartesian.Faces using (Dim; var; _·_)
open import Cartesian.Decision using (Decide)
open import Cartesian.Pointed
open import Cartesian.ProbeTypes using (Hom; Based; BasedFamily; based-pi; module Model)
open import Cartesian.ProbeLines using (Finite; equal; module Probe)
open import Cartesian.ProbeArrow using (module Interpretation)
open import Cartesian.Anchored using (module Criterion)
open import Cartesian.Observed using (module AtProbe)
open import Cartesian.Monodromy using (Fixed; Stationary; module Marked; module FiniteProbe)
import Cartesian.Monodromy as Loops
open import Cartesian.ProgramKan using (module Theorem)
open import Cartesian.OpenProducts using (module Reindex)
open import Cartesian.Container using (IsSet)
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules)

private
  variable
    J X Y : Set
    h i j : Level

terminal : ∀ J → Type J lzero
terminal J = ⊤ , λ _ _ → reset ⊤ tt

const : ∀ {J} (B : Type J j) → Family (terminal J) j
const B = (λ _ → fst B) , λ α _ _ → snd B α

Displayed : (A : Type J i) → Family A j → Set (i ⊔ j)
Displayed A D = ∀ α x u → Fixed (snd (data-at A D) α x u)

module Products (M : Rules) (S : Signature) (s : IsSet (Command S)) where
  open Runtime M S s using (arrow)
  open Theorem M S s using (returned; leaf)

  module Over {J i j} (A : Type J i) (D : Family A j) where
    private
      K = snd (data-at A D)
      test : Displayed A D → BasedFamily (forget A) (data-at A D)
      test h α x y = Criterion.separates (K α x y) (K α x y)
        (λ z p _ _ → h α x y z p)

    -- No test on A, nor a decision procedure for its equality.
    pure : Displayed A D → Stationary (product A D)
    pure h = Marked.stationary (product A D) (based-pi M (forget A) (data-at A D) (test h))
    protected : Displayed A D → Stationary (arrow A D)
    protected h = Marked.stationary (arrow A D)
      (Interpretation.Product.based M S s (forget A) (data-at A D) (test h))

  module Constant {J j} (B : Type J j) where
    F = product (terminal J) (const B)
    G = arrow (terminal J) (const B)
    -- These are restrictions of the loop test to two particular
    -- subspaces of functions. No execution eliminator is needed.
    pure : Stationary F → Stationary B
    pure s = Marked.stationary B λ α z u x y e → cong (λ f → f tt tt)
      (Marked.based F s α (λ _ → z) (λ _ _ → u) (λ _ _ → x) (λ _ _ → y)
        (cong (λ a → (λ _ → fst a) , (λ _ _ → fst (snd a)) , λ _ _ → snd (snd a)) e))

    protected : Stationary G → Stationary B
    protected s = Marked.stationary B λ α z u x y e → cong (λ f → f tt tt leaf)
      (Marked.based G s α (λ _ → returned , λ _ → z)
        (λ _ _ _ → u) (λ _ _ _ → x) (λ _ _ _ → y)
        (cong (λ a → (λ _ → returned , λ _ → fst a) ,
          (λ _ _ _ → fst (snd a)) , (λ _ _ _ → snd (snd a))) e))

  module Substitute {V} (eq : Decide V) {X i j}
      (A : Type (Model.Env M eq X) i) (D : Family A j) where
    open Model M eq using (Env)
    open Loops.For M eq using (module AtType)

    -- A change of dimension names and any map on the argument.
    module Along {Y h} (δ : X → Dim Y) (B : Type (Env Y) h)
        (f : Hom (forget B) (forget (pull (λ ρ → ρ · δ) A))) where
      D′ = Reindex.family (λ ρ → ρ · δ) A B f D
      test : Displayed A D → Displayed B D′
      test h ρ y u = h (ρ · δ) (fst f y) (snd f ρ y u)
      pure : Displayed A D → AtType.All (product B D′)
      pure h = AtType.from-loops (product B D′) (Over.pure B D′ (test h))
      protected : Displayed A D → AtType.All (arrow B D′)
      protected h = AtType.from-loops (arrow B D′) (Over.protected B D′ (test h))

  module Test {V} (k : Finite V) {X i j}
      (A : Type (Model.Env M (equal k) X) i) (D : Family A j) where
    eq = equal k
    open Model M eq using (Env; unit-at)
    open AtProbe M eq (forget A) using (Table; read)
    open Loops.For M eq using (module AtType)
    module AtArgument (α : Env X) (x : fst A) (g : Table α x) where
      f : Hom (forget (terminal (Env V))) (forget (pull (λ ρ → ρ · α) A))
      f = (λ _ → x) , λ ρ _ _ → g ρ
      module Check = Substitute.Along eq A D α (terminal (Env V)) f using (D′; pure; protected)
      result : Type (Env V) j
      result = fst D x , λ ρ → snd D (ρ · α) x (g ρ)
      same : Check.D′ ≡ const result
      same = refl

    Pure Protected TestResult : Set (i ⊔ lsuc j)
    Pure = ∀ α x g → AtType.All (Constant.F (AtArgument.result α x g))
    Protected = ∀ α x g → AtType.All (Constant.G (AtArgument.result α x g))
    TestResult = ∀ α x g → AtType.All (AtArgument.result α x g)

    pure : Displayed A D → Pure
    pure d α x g = AtArgument.Check.pure α x g d
    protected : Displayed A D → Protected
    protected d α x g = AtArgument.Check.protected α x g d

    private
      K = snd (data-at A D)
      H = snd (forget A)
      adjust : ∀ {α β} x (p : α ≡ β) u → Fixed (K α x u) →
        Fixed (K β x (subst (λ ρ → H ρ x) p u))
      adjust x refl u d = d
      observe : (∀ α x g → Stationary (AtArgument.result α x g)) → Displayed A D
      observe d α x u with Probe.covered M eq k (forget A) (AtType.travel A) α x u
      ... | g , e = subst (λ y → Fixed (K α x y)) e (adjust x (unit-at α) (g var) (d α x g var))

    from-result : TestResult → Displayed A D
    from-result d = observe λ α x g →
      FiniteProbe.to-loops M k (AtArgument.result α x g) (d α x g)
    from-pure : Pure → Displayed A D
    from-pure d = observe λ α x g →
      let Y = AtArgument.result α x g in Constant.pure Y
        (FiniteProbe.to-loops M k (Constant.F Y) (d α x g))
    from-protected : Protected → Displayed A D
    from-protected d = observe λ α x g →
      let Y = AtArgument.result α x g in Constant.protected Y
        (FiniteProbe.to-loops M k (Constant.G Y) (d α x g))

    results : Displayed A D → TestResult
    results d α x g = AtType.from-loops (AtArgument.result α x g) (λ ρ → d (ρ · α) x (g ρ))
