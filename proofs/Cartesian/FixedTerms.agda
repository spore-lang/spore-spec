{-# OPTIONS --safe --without-K #-}

-- Homogeneous composition for open terms. The carrier is fixed
-- only along the filling coordinate. The other dimensions and
-- the dependent term context may change simultaneously.
module Cartesian.FixedTerms where

open import Foundation
open import Cartesian.Faces using (Dim; end; act-dim; act-assoc; _·_; Cof; Active; restrict)
open import Cartesian.Uniform using (world; restrict-side; module Pull)
open import Cartesian.Decision using (Decide; module Test)
open import Cartesian.OpenBox using (module Row)
open import Cartesian.PointedComposition using (module Operations)
open import Cartesian.Filling using (Composition)
open import Cartesian.Pointed using (Pointed; Type; Family; El; specialize; forget; pull; homogeneous; basepoint)
open import Cartesian.OpenTerms using (module RulesAt)
open import Cartesian.OpenProducts using (Term; evaluate; module Reindex)
open import Cartesian.ProbeTypes using (Hom; module Model)
open import Cartesian.Axis using (module Display)
open import PathRules using (Rules; module Derived)

module For (M : Rules) {V} (eq : Decide V) where
  open Model M eq using (Env; module Realize)
  open Display M eq using (Place)
  open Derived M using (funext)
  open Test eq using (active?; coord?)
  open Composition using (compose; same; on-wall)
  module Ops = Operations eq using (module Fixed; module AtSource)

  -- Use the original attached walls. Alignment accounts for
  -- non-reflexive changes of the shared representative.
  module Reading {i} {Z : Set i} (H : Z → Pointed i) (z : Z) (a : fst (H z)) where
    module Part r = Row.AtSource eq (λ _ → H) r z a using (System; module System; module Change; read; solve; same; applied; free)
    module Aligned r = Ops.AtSource (λ _ → H) r z a using (aligned)
    module Op = Ops.Fixed (H z) using (hcom; free; stable)

    solve : ∀ {P r} → Part.System r P → Dec P → Dim V → fst (H z)
    solve {r = r} b h = compose (Op.hcom h) (Aligned.aligned r b)

    -- Compare two checks of the same box, allowing different
    -- coordinates, face witnesses and representations of walls.
    compare-systems : ∀ {r r′ P Q} → r ≡ r′ → (b : Part.System r P) (c : Part.System r′ Q)
      (f : P → Q) (g : Q → P) → (∀ t p → Part.read r (Part.System.side b p) t ≡
        Part.read r′ (Part.System.side c (f p)) t) → ∀ h k t → solve b h t ≡ solve c k t
    compare-systems refl b c f g h = Op.stable (Aligned.aligned _ b) (Aligned.aligned _ c) f g refl h

    -- Exactly when does the constant-family instance of dependent
    -- composition give the very same answer at every target?
    Resets = homogeneous (H z) a ≡ basepoint (H z)
    Agrees : Set (lsuc lzero ⊔ i)
    Agrees = ∀ {P r} (b : Part.System r P) h t → solve b h t ≡ Part.solve r b h t

    sufficient : Resets → Agrees
    sufficient e {r = r} b h t = by h (coord? r t)
      where
        by : ∀ k → Dec (r ≡ t) → solve b k t ≡ Part.solve r b k t
        by (yes p) _ = trans (on-wall (Op.hcom (yes p)) (Aligned.aligned r b) t p)
          (sym (Part.applied r b (yes p) t p))
        by (no n) (no m) = trans (Op.free (no n) (Aligned.aligned r b) t n m)
          (trans e (sym (Part.free r b (no n) t n m)))
        by (no n) (yes p) = at-source t p
          where
            at-source : ∀ u → r ≡ u → solve b (no n) u ≡ Part.solve r b (no n) u
            at-source .r refl = trans (same (Op.hcom (no n)) (Aligned.aligned r b))
              (sym (Part.same r b (no n)))

    necessary : Agrees → Resets
    necessary e = e blank (no id) (end true)
      where
        blank : Part.System (end false) ⊥
        Part.System.side blank ()
        Part.System.agree blank ()

    -- Compare independently calculated sides and source names.
    module Move {P Q r} (f : Q → P) (g : P → Q) (b : Part.System r P) where
      walls : ∀ {s} → r ≡ s → Part.System s Q
      walls refl = Part.Change.pulled r f g b

      stable : ∀ {s} (e : r ≡ s) h k t → solve b h t ≡ solve (walls e) k t
      stable refl = Op.stable (Aligned.aligned _ b) (Aligned.aligned _ (walls refl))
        g f refl (λ t p → cong (λ w → Part.read r w t) (Part.System.agree b p (f (g p))))

  module Context {X h i} (Γ : Type (Env X) h) (A : Family Γ i) where
    fixed : Family (pull {V = Place X} fst Γ) i
    fixed = fst A , λ α → snd A (fst α)
    module C = RulesAt.Context M eq Γ fixed using (Whole; value; module Box; module Probe)
    open C public using (Whole; value)

    module Source (r : Dim X) (φ : Cof X) (a : Term Γ A) where
      open C.Box r φ a public using (Walls; Present; piece; branch; module Part)
      module Here α x u = Reading (snd A α x u) (fst a x) (snd a α x u)
        using (solve; Resets; sufficient; module Op; module Aligned; module Move)
      fill : Walls → Whole
      fill b = fst a , λ { (α , t) x u → Here.solve α x u (b α x u) (active? φ α) t }

      hcom : Walls → Dim X → Term Γ A
      hcom b = value (fill b)
      initial : ∀ b → hcom b r ≡ a
      initial b = cong (fst a ,_) (funext λ α → funext λ x → funext λ u →
        same (Here.Op.hcom α x u (active? φ α)) (Here.Aligned.aligned α x u _ (b α x u)))

      applied : ∀ b α x u t p → snd (fill b) (α , t) x u ≡
        Part.read α x u (Part.System.side (b α x u) p) t
      applied b α x u = on-wall (Here.Op.hcom α x u (active? φ α))
        (Here.Aligned.aligned α x u _ (b α x u))

      boundary : ∀ b α x u t p → (fst a x , snd (fill b) (α , t) x u) ≡
        C.Probe.at α x u t (fst (Part.System.side (b α x u) p))
      boundary b α x u t p = trans (cong (fst a x ,_) (applied b α x u t p))
        (Row.AtSource.boundary eq (λ _ → snd A α x u) _ (fst a x) (snd a α x u)
          (Part.System.side (b α x u) p) t)

      free : ∀ b α x u t → ¬ Active φ α → ¬ (act-dim α r ≡ t) →
        snd (fill b) (α , t) x u ≡ homogeneous (snd A α x u (fst a x)) (snd a α x u)
      free b α x u = Here.Op.free α x u (active? φ α) (Here.Aligned.aligned α x u _ (b α x u))

      agrees : (∀ α x u → Here.Resets α x u) → ∀ b → fill b ≡ C.Box.fill r φ a b
      agrees h b = cong (fst a ,_) (funext λ { (α , t) → funext λ x → funext λ u →
        Here.sufficient α x u (h α x u) (b α x u) (active? φ α) t })

      -- Evaluating an open system gives a system at a value.
      -- An observer can also supply walls just at that value.
      module AtEnv (γ : El Γ) where
        cap = evaluate Γ A a γ
        module Local α = Part α (fst γ) (snd γ α) using (System; module System)
        Choices : Set i
        Choices = ∀ α → Local.System α (Active φ α)
        constant : Choices
        Local.System.side (constant α) _ = (fst cap , (λ _ → snd cap α)) , refl
        Local.System.agree (constant α) _ _ = refl

        result : Choices → Dim X → El (specialize Γ A γ)
        result w t = fst cap , λ α → Here.solve α (fst γ) (snd γ α)
          (w α) (active? φ α) (act-dim α t)
        restrict-to : Walls → Choices
        restrict-to w α = w α (fst γ) (snd γ α)
        computes : ∀ w t → evaluate Γ A (hcom w t) γ ≡ result (restrict-to w) t
        computes w t = refl

    entire : ∀ r φ w {a} (p : value w r ≡ a) b → Source.Present r φ a b w p →
             Source.fill r φ a b ≡ w
    entire r φ w refl b occurs = cong (fst w ,_) (funext λ { (α , t) → funext λ x → funext λ u →
      let e = occurs α x u in trans (F.applied b α x u t (fst e))
        (cong (λ h → F.Part.read α x u h t) (snd e)) })
      where module F = Source r φ (value w r) using (applied; module Part)

  module Change {X Y h i j} (Γ : Type (Env X) h) (A : Family Γ i) (δ : X → Dim Y)
      (Δ : Type (Env Y) j) (f : Hom (forget Δ) (forget (pull (λ ρ → ρ · δ) Γ))) where
    module Sub = Reindex (λ ρ → ρ · δ) Γ Δ f using (family; term)
    module L = Context Γ A using (fixed; Whole; module Source)
    module N = Context Δ (Sub.family A) using (Whole; value; entire; module Source; module C)
    open RulesAt.Change M eq Γ L.fixed δ Δ f public using (change)

    module Recompute (r : Dim X) (φ : Cof X) (a : Term Γ A) (b : L.Source.Walls r φ a) where
      module Old = L.Source r φ a using (fill; hcom; module Here)
      module New = N.Source (act-dim δ r) (restrict δ φ) (Sub.term A a)
        using (Walls; fill; hcom; initial; boundary; Present; module Part)
      private
        original = Pull.original {A = Realize.object (forget Γ)} δ φ
        module Step ρ x u = Old.Here.Move (ρ · δ) (fst f x) (snd f ρ x u)
          (original (world V ρ)) (restrict-side δ φ (world V ρ))
          (b (ρ · δ) (fst f x) (snd f ρ x u)) using (walls; stable)
        start : (ρ : Env Y) → act-dim (ρ · δ) r ≡ act-dim ρ (act-dim δ r)
        start ρ = sym (act-assoc ρ δ r)

      walls : New.Walls
      walls ρ x u = Step.walls ρ x u (start ρ)

      stable : change (Old.fill b) ≡ New.fill walls
      stable = cong (fst (Sub.term A a) ,_) (funext λ { (ρ , t) → funext λ x → funext λ u →
        Step.stable ρ x u (start ρ) (active? φ (ρ · δ)) (active? (restrict δ φ) ρ) t })

      -- Recompute the projection at the changed target. In
      -- particular the substitution can identify two endpoints.
      project : ∀ t → Sub.term A (Old.hcom b t) ≡ New.hcom walls (act-dim δ t)
      project t = trans
        (cong (fst (Sub.term A a) ,_) (funext λ ρ →
          cong (λ q → snd (change (Old.fill b)) (ρ , q)) (sym (act-assoc ρ δ t))))
        (cong (λ k → N.value k (act-dim δ t)) stable)

      diagonal : ∀ t → act-dim δ r ≡ act-dim δ t → Sub.term A (Old.hcom b t) ≡ Sub.term A a
      diagonal t e = trans (project t) (trans (cong (New.hcom walls) (sym e)) (New.initial walls))

      new-wall : ∀ ρ x u t p →
        (fst (Sub.term A a) x , snd (change (Old.fill b)) (ρ , t) x u) ≡
          N.C.Probe.at ρ x u t (fst (New.Part.System.side (walls ρ x u) p))
      new-wall ρ x u t p = trans (cong (λ k → fst k x , snd k (ρ , t) x u) stable)
        (New.boundary walls ρ x u t p)

      entire : ∀ w (p : N.value w (act-dim δ r) ≡ Sub.term A a) →
        New.Present walls w p → change (Old.fill b) ≡ w
      entire w p z = trans stable (N.entire (act-dim δ r) (restrict δ φ) w p walls z)
