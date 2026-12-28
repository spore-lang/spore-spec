{-# OPTIONS --safe --without-K #-}

-- The arrow rule in an arbitrary dependent context. The same
-- open terms are used in abstraction, filling and application.
module Cartesian.OpenProducts where

open import Foundation
open import Cartesian.Faces using (Dim; _·_)
open import Cartesian.Decision using (Decide)
open import Cartesian.Container using (IsSet)
open import Cartesian.Pointed hiding (module Change; module Runtime)
import Cartesian.Pointed as P
open import Cartesian.ProbeTypes using (Hom; module Model)
open import Cartesian.ProbeContext using (Section; module Pair)
open import Cartesian.Axis using (module Display)
open import Cartesian.OpenTerms using (module RulesAt)
open import Cartesian.Traces using (module Trees)
open import Cartesian.Higher using (Iso; encode; decode)
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules)

private
  variable
    J I : Set
    h i j : Level

Term : (Γ : Type J h) → Family Γ i → Set (h ⊔ i)
Term Γ A = Section (forget Γ) (data-at Γ A)

evaluate : (Γ : Type J h) (A : Family Γ i) → Term Γ A → ∀ γ → El (specialize Γ A γ)
evaluate Γ A (t , k) (z , u) = t z , λ α → k α z (u α)

-- Change dimensions and term variables at once. The second
-- component of the substitution may depend on the current mark.
module Reindex {I J h j} (δ : I → J) (Γ : Type J h) (Δ : Type I j)
    (σ : Hom (forget Δ) (forget (pull δ Γ))) where
  family : ∀ {i} → Family Γ i → Family Δ i
  family A = (λ z → fst A (fst σ z)) , λ β z u → snd A (δ β) (fst σ z) (snd σ β z u)
  term : ∀ {i} (A : Family Γ i) → Term Γ A → Term Δ (family A)
  term A a = (λ z → fst a (fst σ z)) , λ β z u → snd a (δ β) (fst σ z) (snd σ β z u)
  under : ∀ {i} (A : Family Γ i) → Hom (forget (sum Δ (family A))) (forget (pull δ (sum Γ A)))
  under A = (λ z → fst σ (fst z) , snd z) , λ β z u → snd σ β (fst z) (fst u) , snd u

module Scope {J h i} (Γ : Type J h) (A : Family Γ i) where
  ΓA = sum Γ A

  pair : ∀ γ → El (specialize Γ A γ) → El ΓA
  pair (z , u) (x , v) = (z , x) , λ α → u α , v α

  module Over {j} (D : Family ΓA j) where
    at-env : (γ : El Γ) → Family (specialize Γ A γ) j
    at-env (z , u) = (λ x → fst D (z , x)) , λ α x y → snd D α (z , x) (u α , y)

    Π : Family Γ (i ⊔ j)
    Π = (λ z → ∀ x → fst D (z , x)) , λ α z u f →
        reset (∀ x y → fst (snd D α (z , x) (u , y) (f x)))
          (λ x y → basepoint (snd D α (z , x) (u , y) (f x)))

    abstract-pure : Iso (Term ΓA D) (Term Γ Π)
    abstract-pure = Pair.Result.abstracts (forget Γ) (data-at Γ A) (data-at ΓA D)

    specializes : ∀ γ → specialize Γ Π γ ≡ product (specialize Γ A γ) (at-env γ)
    specializes γ = refl

  module Runtime {j} (D : Family ΓA j) (R : Rules) (S : Signature) (s : IsSet (Command S)) where
    module Effect = P.Runtime R S s using (protected; arrow; module With)
    open Over D using (at-env)
    open Trees R S s using (Program)

    body = Effect.protected ΓA D
    arrow = Over.Π body
    abstraction : Iso (Term ΓA body) (Term Γ arrow)
    abstraction = Over.abstract-pure body

    specializes : ∀ γ → specialize Γ arrow γ ≡ Effect.arrow (specialize Γ A γ) (at-env γ)
    specializes γ = refl

    module AtEnv (γ : El Γ) where
      module F = Effect.With (specialize Γ A γ) (at-env γ) using (call; module Given; quiet; no-force)
      call : Term Γ arrow → ∀ x → Program (El (specialize ΓA D (pair γ x)))
      call t = F.call (evaluate Γ arrow t γ)

      run : Term ΓA body → ∀ x → Program (El (specialize ΓA D (pair γ x)))
      run b x = encode (F.Given.representation x) (evaluate ΓA body b (pair γ x))

      beta : ∀ b x → call (encode abstraction b) x ≡ run b x
      beta b x = refl
      eta : ∀ f → encode abstraction (decode abstraction f) ≡ f
      eta f = refl

module Active (R : Rules) {V} (eq : Decide V) {X h i j}
              (Γ : Type (Model.Env R eq X) h)
              (A : Family (pull {V = Display.Place R eq X} fst Γ) i)
              (D : Family (sum (pull fst Γ) A) j)
              (S : Signature) (s : IsSet (Command S)) where
  open Model R eq using (Env)
  open Display R eq using (Place; rename)
  module Open = RulesAt R eq using (module Context; module Change)
  Γ⁺ = pull {V = Place X} fst Γ
  module Functions = Scope.Runtime Γ⁺ A D R S s using
    (arrow; body; abstraction; module AtEnv)
  open Functions public using (arrow; body; abstraction; module AtEnv)
  open Open.Context Γ arrow public using (AtDim; Whole; value; module Box; module Empty)

  module Fill (r : Dim X) (φ : Cartesian.Faces.Cof X) (a : AtDim r) (b : Box.Walls r φ a) where
    answer : Term Γ⁺ arrow
    answer = Box.fill r φ a b
    same = Box.same r φ a b
    on-wall = Box.on-wall r φ a b
    -- Pick any environment and argument after constructing the fill.
    apply : ∀ γ x → Trees.Program R S s (El (specialize (sum Γ⁺ A) D (Scope.pair Γ⁺ A γ x)))
    apply γ = AtEnv.call γ answer

    module Again {Y n} (δ : X → Dim Y) (Δ : Type (Env Y) n)
        (f : Hom (forget Δ) (forget (pull (λ ρ → ρ · δ) Γ))) where
      Δ⁺ = pull {V = Place Y} fst Δ
      module Arg = Open.Change Γ A δ Δ f using (A′)
      A′ = Arg.A′
      D′ : Family (sum Δ⁺ A′) j
      D′ = (λ p → fst D (fst f (fst p) , snd p)) ,
        λ { (ρ , t) p q → snd D (rename δ (ρ , t)) (fst f (fst p) , snd p)
          (snd f ρ (fst p) (fst q) , snd q) }

      module New = Scope.Runtime Δ⁺ A′ D′ R S s using (arrow; module AtEnv)
      module Sub = Open.Change Γ arrow δ Δ f using (A′; change; module AtBox)
      module Input = Sub.AtBox r φ a using (cap; module Recompute; module New)
      module Fresh = Input.Recompute b using (walls; stable; initial; new-wall)
      open Fresh public using (initial; new-wall)
      rebuild : Sub.A′ ≡ New.arrow
      rebuild = refl
      recomputed : Term Δ⁺ New.arrow
      recomputed = Input.New.fill Fresh.walls
      substitute : Sub.change answer ≡ recomputed
      substitute = Fresh.stable

      -- The new argument can have no predecessor in Γ.
      apply-after : ∀ γ x → New.AtEnv.call γ (Sub.change answer) x ≡ New.AtEnv.call γ recomputed x
      apply-after γ x = cong (λ t → New.AtEnv.call γ t x) substitute
