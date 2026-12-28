{-# OPTIONS --safe --without-K #-}

-- A class closed under further products. The tests are phrased
-- on pure families, before any arrow or control tree is formed.
module Cartesian.FibrantProbe where

open import Foundation
open import Cartesian.Uniform using (Kan)
open import Cartesian.Faces using (Dim; var; end; _+ᵈ_; lift; embed; free; bound; _·_;
                                  act-dim; act-assoc; merge)
open import Cartesian.Decision using (module Test)
open import Cartesian.Context using (Transport)
open import Cartesian.Container using (IsSet)
open import Cartesian.ProbeTypes using (Code; family; pi; module Model)
open import Cartesian.ProbeFamily using (at-code; at-family)
open import Cartesian.ProbeArrow using (module Interpretation)
open import Cartesian.ProbeTest as Tests using ()
open import Cartesian.Observed using (module AtProbe)
open import Cartesian.ProbeLines using (Finite; equal; more; module Probe)
open import Cartesian.Axis using (module Display)
open import Cartesian.AxisProduct using (module Products)
open import Cartesian.BoundNames using (module Family)
open import Cartesian.BindAxis using (module Bind)
open import Cartesian.FrozenProbe using (module Represent)
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules; module Derived)

private
  variable
    X Y : Set
    i j : Level

module Theory (R : Rules) {U} (k : Finite U) where
  eq = equal k
  open Derived R using (funext)
  open Model R eq using (Env; pull-code; composite; module Realize)
  open Probe R eq using (Travel; plug; module Pull; module Complete; covered)
  open Tests.Test R eq using (Raw)
  open Display R eq using (Place; Move; object; pointwise)
  open Bind R eq using (eval; module Along)

  record Admits {X i} (A : Code (Env X) i) : Set (lsuc i) where
    constructor admit
    field
      fixed : Raw A
      travel : Travel A
  open Admits public

  module Name {X i} (A : Code (Env X) i) where
    module TestsAt = Family R eq A using (All; fixed; travel)

    -- Test just the one extra name over the probe itself.
    Coercions : Set (lsuc i)
    Coercions = ∀ (l : X → Dim (⊤ +ᵈ U)) → Transport (object (at-code (eval l) A))

    from-cubes : AtProbe.Covered R eq A → Coercions → Travel A
    from-cubes cover act l s t z a with Test.coord? eq s t
    ... | yes p = subst (λ d → snd A (plug d · l) z) p a
    ... | no n =
      let h = fst (cover (plug s · l) z a)
      in Represent.step-to R eq (at-code (eval l) A) (act l) var s t n z
           (Along.collect l A (var , s) z h)

    module In {Y} (δ : X → Dim (⊤ +ᵈ Y)) where
      private
        line : Env Y → X → Dim (⊤ +ᵈ U)
        line α = lift α · δ

        rename : ∀ α d → plug d · line α ≡ eval δ (α , d)
        rename α d = funext λ x → trans (act-assoc (plug d) (lift α) (δ x))
          (cong (λ γ → act-dim γ (δ x)) same)
          where
            plain : ∀ t → act-dim (plug d) (embed t) ≡ t
            plain (end _) = refl
            plain (var _) = refl
            same : plug d · lift α ≡ merge (λ _ → d) α
            same = funext λ { (bound _) → refl ; (free x) → plain (α x) }

      move : Travel A → Move (at-code (eval δ) A)
      move go = pointwise (at-code (eval δ) A) λ α s t _ z a →
        subst (λ γ → snd A γ z) (rename α t)
          (go (line α) s t z (subst (λ γ → snd A γ z) (sym (rename α s)) a))

      module Fill (a : Admits A) = Along.Build δ A (fixed a) (move (travel a))
        using (whole; coe; module Reindex)

    to-cubes : Admits A → AtProbe.Covered R eq A × Coercions
    to-cubes a = covered k A (travel a) , λ l → In.Fill.coe l a

    -- Exact at the level of existence. Individually chosen
    -- fillers need not coincide with the uniform ones built here.
    necessary : Admits A → AtProbe.Covered R eq A × TestsAt.All
    necessary a = covered k A (travel a) , λ l → In.Fill.whole l a

    sufficient : AtProbe.Covered R eq A → TestsAt.All → Admits A
    sufficient c K = admit (TestsAt.fixed K) (TestsAt.travel c K)

  reindex : (δ : X → Dim Y) (A : Code (Env X) i) → Admits A → Admits (pull-code δ A)
  fixed (reindex δ A a) σ = subst (λ C → Kan (Realize.object C))
    (sym (composite δ σ A)) (fixed a (σ · δ))
  travel (reindex δ A a) = Pull.slide δ A (travel a)

  module Over {X i j} (A : Code (Env X) i) (D : family A j) where
    H = snd A
    K = snd D
    Input : ∀ {V} → (Env V → Env X) → fst A → Set i
    Input P x = ∀ ρ → H (P ρ) x

    result : ∀ {V} (P : Env V → Env X) x → Input P x → Code (Env V) j
    result P x g = fst D x , λ ρ z → K (P ρ) x (g ρ) z

    -- The family is tested only on actual arguments over name
    -- substitutions. There is no premise on a function space.
    Displayed : Set (i ⊔ lsuc j)
    Displayed = ∀ {V} (δ : X → Dim V) x g → Admits (result (λ ρ → ρ · δ) x g)

    again : (δ : X → Dim Y) → Displayed → ∀ {V} (σ : Y → Dim V) x g →
      Admits (result (λ ρ → (ρ · σ) · δ) x g)
    again δ d σ = subst (λ P → ∀ x g → Admits (result P x g))
      (funext λ ρ → funext λ x → act-assoc ρ σ (δ x)) (d (σ · δ))

    module Given (a : Admits A) (d : Displayed) where
      private
        module Static = AtProbe.Returns.Given R eq A D (covered k A (travel a))
          (λ α x g → fixed (d α x g)) using (module Pure; module Protected)

        -- Extend the target reading over the new name and the
        -- old probe simultaneously. No lifting of a point through
        -- a noninvertible argument restriction is used.
        deliver : ∀ l s t x y z → (∀ u → K (plug s · l) x u z) → K (plug t · l) x y z
        deliver l s t x y z source =
          let g = Complete.extend (more k) l A (travel a) x (plug t) y
              back = Complete.returns (more k) l A (travel a) x (plug t) y
              b = travel (d l x g) var s t z (source (g (plug s)))
          in subst (λ u → K (plug t · l) x u z) back b

      pure : Admits (pi A D)
      fixed pure = Static.Pure.all
      travel pure l s t f p x y = deliver l s t x y (f x) (p x)

      module Runtime (S : Signature) (commands : IsSet (Command S)) where
        open Interpretation R S commands using (arrow)
        protected : Admits (arrow A D)
        fixed protected = Static.Protected.all S commands
        travel protected l s t f p x y leaf =
          deliver l s t x y (snd (f x) leaf) (λ u → p x u leaf)

        module Active {Y} (δ : X → Dim (⊤ +ᵈ Y)) where
          open Name.In.Fill (arrow A D) δ protected public using (whole; coe; module Reindex)
          open Products.Domain.Over.Application R eq (at-code (eval δ) A) (at-family (eval δ) A D)
            S commands public using (functions; call; natural-call; apply-fill; returns; module Local)
          module Change {V} (σ : Y → Dim V) =
            Products.Across R eq σ (at-code (eval δ) A) (at-family (eval δ) A D)
              S commands using (rebuild; module Local)

          checked : Kan functions
          checked = whole
