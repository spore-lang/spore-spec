{-# OPTIONS --safe --without-K #-}

-- Cartesian composition on interpreted open terms. All dimensions
-- and arbitrary dependent term contexts can be substituted at once.
-- There is no family of comparison paths indexed by restrictions
-- among the inputs to this rule.
module Cartesian.OpenTerms where

open import Foundation
open import Cartesian.Faces using (Dim; end; act-dim; act-assoc; _·_; Cof; Active; restrict; surface; const)
open import Cartesian.Uniform using (world; restrict-side; module Pull)
open import Cartesian.Decision using (Decide; module Test)
open import Cartesian.Pointed hiding (module Change)
open import Cartesian.OpenBox using (module Row)
open import Cartesian.ProbeTypes using (Hom; module Model)
open import Cartesian.ProbeContext using (Section)
open import Cartesian.Axis using (module Display)
open import PathRules using (Rules; module Derived)

module RulesAt (R : Rules) {V} (eq : Decide V) where
  open Model R eq using (Env; module Realize)
  open Display R eq using (Place; rename)
  open Test eq using (active?)
  open Derived R using (funext)

  module Context {X h i} (Γ : Type (Env X) h) (A : Family (pull {V = Place X} fst Γ) i) where
    G = snd (forget Γ)
    Z = fst A
    H : ∀ α γ → G α γ → Dim V → Z γ → Pointed i
    H α γ u t = snd A (α , t) γ u
    module Probe α γ u = Row eq (H α γ u) using (at; Values; module AtSource)

    axis : Dim X → Family Γ i
    axis t = Z , λ α γ u → H α γ u (act-dim α t)

    -- These types are ordinary sections in the context semantics.
    AtDim : Dim X → Set (h ⊔ i)
    AtDim t = Section (forget Γ) (data-at Γ (axis t))
    Whole = Section (forget (pull fst Γ)) (data-at (pull fst Γ) A)

    value : Whole → ∀ t → AtDim t
    value (z , g) t = z , λ α → g (α , act-dim α t)

    module Box (r : Dim X) (φ : Cof X) (a : AtDim r) where
      module Part α γ u = Probe.AtSource α γ u (act-dim α r) (fst a γ) (snd a α γ u)
        using (System; solve; same; applied; on-wall; read; Wall; module System)
      Walls : Set (h ⊔ i)
      Walls = ∀ α γ u → Part.System α γ u (Active φ α)

      fill : Walls → Whole
      fill b = fst a , λ { (α , t) γ u → Part.solve α γ u (b α γ u) (active? φ α) t }

      same-marks : ∀ b → snd (value (fill b) r) ≡ snd a
      same-marks b = funext λ α → funext λ γ → funext λ u →
        Part.same α γ u (b α γ u) (active? φ α)
      same : ∀ b → value (fill b) r ≡ a
      same b = cong (fst a ,_) (same-marks b)

      -- A wall may have a distinct representative for its tag.
      -- The comparison takes place in the original dependent pair.
      on-wall : ∀ b α γ u t p →
        (fst a γ , snd (fill b) (α , t) γ u) ≡
          Probe.at α γ u t (fst (Part.System.side (b α γ u) p))
      on-wall b α γ u t = Part.on-wall α γ u (b α γ u) (active? φ α) t

      -- Restrict an ordinary attached section to one actual
      -- reading, retaining the path supplied with the attachment.
      piece : ∀ w → value w r ≡ a → ∀ α γ u → Part.Wall α γ u
      piece w p α γ u = (fst w γ , (λ t → snd w (α , t) γ u)) ,
        cong (λ e → fst e γ , snd e α γ u) p

      -- A branch is present if every row sees that branch, with
      -- its actual shared attachment. No equality of the other
      -- witnesses of activity is needed.
      Present : Walls → (w : Whole) → value w r ≡ a → Set (h ⊔ i)
      Present b w p = ∀ α γ u → Σ (Active φ α) λ q →
        Part.System.side (b α γ u) q ≡ piece w p α γ u

      selected : ∀ b α γ u t {w} (p : value w r ≡ a) →
        (Σ (Active φ α) λ q → Part.System.side (b α γ u) q ≡ piece w p α γ u) →
        snd (fill b) (α , t) γ u ≡ Part.read α γ u (piece w p α γ u) t
      selected b α γ u t p (q , e) = trans (Part.applied α γ u (b α γ u) (active? φ α) t q)
        (cong (λ w → Part.read α γ u w t) e)

      branch : ∀ w (p : value w r ≡ a) → Walls
      Part.System.side (branch w p α γ u) _ = piece w p α γ u
      Part.System.agree (branch w p α γ u) _ _ = refl

    -- Eliminate the WHOLE attachment. A pointwise argument
    -- identifying the shared tag in different ways would not do.
    entire : ∀ r φ w {a} (p : value w r ≡ a) b → Box.Present r φ a b w p → Box.fill r φ a b ≡ w
    entire r φ w refl b occurs = cong (fst w ,_) (funext λ { (α , t) → funext λ γ → funext λ u →
      Box.selected r φ (value w r) b α γ u t {w} refl (occurs α γ u) })

    module Empty (r : Dim X) (a : AtDim r) where
      open Box r (surface (const false)) a
      empty : Walls
      Part.System.side (empty α γ u) ()
      Part.System.agree (empty α γ u) ()
      coe : Whole
      coe = fill empty
      initial : value coe r ≡ a
      initial = same empty

  module Change {X Y h i j} (Γ : Type (Env X) h) (A : Family (pull {V = Place X} fst Γ) i)
       (δ : X → Dim Y) (Δ : Type (Env Y) j) (f : Hom (forget Δ) (forget (pull (λ ρ → ρ · δ) Γ))) where
    A′ : Family (pull {V = Place Y} fst Δ) i
    A′ = (fst A ∘ fst f) , λ { (ρ , t) γ u → snd A (rename δ (ρ , t)) (fst f γ) (snd f ρ γ u) }

    module L = Context Γ A using (Z; H; G; AtDim; Whole; value; module Probe; module Box)
    module N = Context Δ A′ using (entire; H; G; AtDim; Whole; value; module Box; module Probe)
    change : L.Whole → N.Whole
    change (c , g) = (λ γ → c (fst f γ)) ,
      λ { (ρ , t) γ u → g (rename δ (ρ , t)) (fst f γ) (snd f ρ γ u) }

    module AtBox (r : Dim X) (φ : Cof X) (a : L.AtDim r) where
      module Old = L.Box r φ a using (fill; Walls)
      private
        old = Pull.original {A = Realize.object (forget Γ)} δ φ
        start : ∀ (ρ : Env Y) → act-dim (ρ · δ) r ≡ act-dim ρ (act-dim δ r)
        start ρ = sym (act-assoc ρ δ r)

      cap : N.AtDim (act-dim δ r)
      cap = (λ γ → fst a (fst f γ)) , λ ρ γ u →
        subst (λ t → fst (N.H ρ γ u t (fst a (fst f γ)))) (start ρ)
          (snd a (ρ · δ) (fst f γ) (snd f ρ γ u))

      module New = N.Box (act-dim δ r) (restrict δ φ) cap using (fill; Walls; on-wall; same; Present; module Part)
      module Recompute (b : Old.Walls) where
        module Each (ρ : Env Y) (γ : fst Δ) (u : N.G ρ γ) =
          Row.Shift eq (N.H ρ γ u) (start ρ) (fst a (fst f γ))
            (snd a (ρ · δ) (fst f γ) (snd f ρ γ u)) (old (world V ρ)) (restrict-side δ φ (world V ρ))
            (b (ρ · δ) (fst f γ) (snd f ρ γ u)) using (pulled; stable)

        walls : New.Walls
        walls = Each.pulled

        -- Equality of entire open terms, including every new
        -- assignment and argument of the substituted context.
        stable-marks : snd (change (Old.fill b)) ≡ snd (New.fill walls)
        stable-marks = funext λ { (ρ , t) → funext λ γ → funext λ u →
          Each.stable ρ γ u (active? φ (ρ · δ)) (active? (restrict δ φ) ρ) t }
        stable : change (Old.fill b) ≡ New.fill walls
        stable = cong (fst cap ,_) stable-marks

        initial : N.value (change (Old.fill b)) (act-dim δ r) ≡ cap
        initial = trans (cong (λ k → N.value k (act-dim δ r)) stable) (New.same walls)

        new-wall : ∀ ρ γ u t p →
          (fst cap γ , snd (change (Old.fill b)) (ρ , t) γ u) ≡
            N.Probe.at ρ γ u t (fst (New.Part.System.side (walls ρ γ u) p))
        new-wall ρ γ u t p = trans
          (cong (λ k → fst k γ , snd k (ρ , t) γ u) stable) (New.on-wall walls ρ γ u t p)

        entire : ∀ w (p : N.value w (act-dim δ r) ≡ cap) →
          New.Present walls w p → change (Old.fill b) ≡ w
        entire w p z = trans stable (N.entire (act-dim δ r) (restrict δ φ) w p walls z)

    module Side (r : Dim X) (φ : Cof X) (w : L.Whole) where
      -- Check membership in the old system only along the new
      -- assignments, even when the face was not active generically.
      Occurs : ∀ {a} → (p : L.value w r ≡ a) → L.Box.Walls r φ a → Set (j ⊔ i)
      Occurs {a} p b = ∀ ρ γ u →
        let α = ρ · δ
            y = fst f γ
            v = snd f ρ γ u in
        Σ (Active φ α) λ q → Row.AtSource.System.side (b α y v) q ≡ L.Box.piece r φ a w p α y v

      entire : ∀ {a} (p : L.value w r ≡ a) b → Occurs p b →
        change (L.Box.fill r φ a b) ≡ change w
      entire refl b occurs = cong (fst (change w) ,_) (funext λ { (ρ , t) → funext λ γ → funext λ u →
        L.Box.selected r φ (L.value w r) b (ρ · δ) (fst f γ) (snd f ρ γ u) t {w} refl (occurs ρ γ u) })

      module Single {a} (p : L.value w r ≡ a) (enabled : ∀ ρ → Active (restrict δ φ) ρ) where
        b = L.Box.branch r φ a w p
        module New = AtBox r φ a using (module New; module Recompute)
        old : change (L.Box.fill r φ a b) ≡ change w
        old = entire p b λ ρ γ u → Pull.original {A = Realize.object (forget Γ)}
          δ φ (world V ρ) (enabled ρ) , refl
        fresh : New.New.fill (New.Recompute.walls b) ≡ change w
        fresh = trans (sym (New.Recompute.stable b)) old
