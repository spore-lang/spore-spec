{-# OPTIONS --safe --without-K #-}

-- For a fixed protected arrow both the function and the
-- protected result reset their local readings off the box.
-- Thus application commutes with *homogeneous* composition,
-- even when the unprotected return type would retain a reading.
module Cartesian.FixedApplication where

open import Foundation
open import Cartesian.Faces using (Dim; act-dim; _·_; Cof; restrict)
open import Cartesian.Decision using (Decide)
open import Cartesian.Pointed using (Type; Family; El; specialize; pull; forget; sum; reset; U; Unit; star; module Runtime)
open import Cartesian.OpenProducts using (Term; evaluate; module Scope; module Reindex)
open import Cartesian.FixedTerms using (module For)
open import Cartesian.OpenMap using (module Sections)
open import Cartesian.ProtectedTerms using (module Effect)
open import Cartesian.ProbeTypes using (Hom; module Model)
open import Cartesian.Container using (IsSet)
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules)

module Given (M : Rules) {V} (eq : Decide V) {X h i j}
    (Γ : Type (Model.Env M eq X) h) (A : Family Γ i) (D : Family (sum Γ A) j)
    (S : Signature) (s : IsSet (Command S)) where
  open Scope.Runtime Γ A D M S s using (arrow; module AtEnv)
  module F = For.Context M eq Γ arrow using (fixed; module Source)
  open Runtime M S s using (protected)
  open Effect M S s using () renaming (module AtEnv to Body)

  module Box (r : Dim X) (φ : Cof X) (a : Term Γ arrow) (b : F.Source.Walls r φ a) where
    module Arrow = F.Source r φ a using (agrees; fill; hcom)
    -- The input is chosen after the box. It need not be in the
    -- image of a previous change of variables.
    module Apply (x : Term Γ A) where
      Result : Family Γ j
      Result = (λ z → fst D (z , fst x z)) , λ α z u → snd D α (z , fst x z) (u , snd x α z u)
      module G = For.Context M eq Γ (protected Γ Result) using (fixed; value; module Source)
      module App = Sections M eq Γ F.fixed G.fixed (λ z f → f (fst x z))
        (λ p z u f k → k (fst x z) (snd x (fst p) z u)) (λ _ _ _ _ → refl)
        using (act; at; module Given)
      module Applied = App.Given r φ a b using (walls; computes)
      module Output = G.Source r φ (App.at r a) using (agrees; fill; hcom)

      entire : App.act (Arrow.fill b) ≡ Output.fill Applied.walls
      entire = trans (cong App.act (Arrow.agrees (λ _ _ _ → refl) b))
        (trans Applied.computes (sym (Output.agrees (λ _ _ _ → refl) Applied.walls)))

      projected : ∀ t → App.at t (Arrow.hcom b t) ≡ Output.hcom Applied.walls t
      projected t = cong (λ y → G.value y t) entire

      application : ∀ t γ → AtEnv.call γ (Arrow.hcom b t) (evaluate Γ A x γ) ≡
        Body.run Γ Result γ (Output.hcom Applied.walls t)
      application t γ = cong (Body.run Γ Result γ) (projected t)

-- Specialize to a single environment *after* any substitution.
-- This also handles individual values which do not extend to
-- terms on all environments. No predecessor of x is requested.
module Instance (M : Rules) {V} (eq : Decide V) {X Y h i j}
    (Γ : Type (Model.Env M eq X) h) (A : Family Γ i) (D : Family (sum Γ A) j)
    (S : Signature) (s : IsSet (Command S)) (δ : X → Dim Y)
    (γ : El (pull (λ ρ → ρ · δ) Γ)) where
  open Scope.Runtime Γ A D M S s using (arrow)
  module F = For.Context M eq Γ arrow using (module Source)
  env : Model.Env M eq Y → Model.Env M eq X
  env ρ = ρ · δ
  One : Type (Model.Env M eq Y) lzero
  One = ⊤ , λ _ _ → reset ⊤ tt
  pt : El One
  pt = tt , λ _ → tt
  f : Hom (forget One) (forget (pull env Γ))
  f = (λ _ → fst γ) , λ ρ _ _ → snd γ ρ
  module Sub = Reindex env Γ One f using (term; family; under)
  A′ = Sub.family A
  D′ = Reindex.family env (sum Γ A) (sum One A′) (Sub.under A) D
  module Target = Scope.Runtime One A′ D′ M S s using (arrow; module AtEnv)
  rebuild : Sub.family arrow ≡ Target.arrow
  rebuild = refl

  module With (r : Dim X) (φ : Cof X) (a : Term Γ arrow) (b : F.Source.Walls r φ a)
              (x : El (specialize One A′ pt)) where
    module Rebuild = For.Change.Recompute M eq Γ arrow δ One f r φ a b using (walls; project)
    arg : Term One A′
    arg = (λ _ → fst x) , λ ρ _ _ → snd x ρ
    module Out = Given.Box.Apply M eq One A′ D′ S s (act-dim δ r) (restrict δ φ)
      (Sub.term arrow a) Rebuild.walls arg using (Result; module Output; module Applied; application)
    open Effect M S s using (module AtEnv)

    apply-after : ∀ t →
      Target.AtEnv.call pt (Sub.term arrow (F.Source.hcom r φ a b t)) x ≡
      AtEnv.run One Out.Result pt (Out.Output.hcom Out.Applied.walls (act-dim δ t))
    apply-after t = trans (cong (λ k → Target.AtEnv.call pt k x) (Rebuild.project t))
      (Out.application (act-dim δ t) pt)

-- At U the fixed action instead retains the code. Already the
-- empty-side composition from 0 to 1 distinguishes the two rules.
module Universe (M : Rules) {V} (eq : Decide V) where
  module Read = For.Reading M eq (snd (U ⊤ lzero) tt) ⊤ (λ _ → reset Bool false)
    using (Resets; Agrees; necessary)

  private
    contradiction : Bool ≡ Unit lzero → ⊥
    contradiction p = apart (subst (λ X → ∀ x y → _≡_ {A = X} x y)
      (sym p) (λ { star star → refl }) false true)
      where
        apart : false ≡ true → ⊥
        apart ()

  keeps-code : ¬ Read.Resets
  keeps-code e = contradiction (cong (λ h → fst (h tt)) e)
  different : ¬ Read.Agrees
  different e = keeps-code (Read.necessary e)
