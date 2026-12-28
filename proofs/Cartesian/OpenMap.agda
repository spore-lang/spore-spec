{-# OPTIONS --safe --without-K #-}

-- Maps preserving the free value commute with dependent
-- composition. Map the original attached walls, including their
-- comparison paths. This covers application to a moving input.
module Cartesian.OpenMap where

open import Foundation
open import Cartesian.Faces using (Dim; act-dim; Cof)
open import Cartesian.Pointed hiding (computes)
open import Cartesian.Decision using (Decide; module Test)
open import Cartesian.OpenTerms using (module RulesAt)
open import Cartesian.OpenBox using (module Row)
open import Cartesian.ProbeTypes using (module Model)
open import Cartesian.Axis using (module Display)
open import PathRules using (Rules; module Derived)

module Cells {V} (eq : Decide V) {i j} {Z : Set i} {W : Set j}
    (H : Dim V → Z → Pointed i) (K : Dim V → W → Pointed j)
    (f : Z → W) (k : ∀ t z → fst (H t z) → fst (K t (f z)))
    (points : ∀ t z → k t z (basepoint (H t z)) ≡ basepoint (K t (f z))) where
  open Test eq using (coord?)
  module F = Row eq H using (Cell; Side; at; Values; module AtSource)
  module G = Row eq K using (Cell; Side; at; Values; module AtSource)
  act : ∀ t → F.Cell t → G.Cell t
  act t (z , a) = f z , k t z a
  send : F.Side → G.Side
  send (z , a) = f z , λ t → k t z (a t)

  module Given (s : Dim V) (z : Z) (a : F.Values z s) where
    module A = F.AtSource s z a using (Wall; read; System; module System; solve; applied; same; free)
    module B = G.AtSource s (f z) (k s z a) using (Wall; read; System; module System; solve; applied; same; free)

    along : A.Wall → B.Wall
    along (w , e) = send w , cong (act s) e

    commute : ∀ w t → k t z (A.read w t) ≡ B.read (along w) t
    commute (w , e) t = via (z , a) e
      where
        via : ∀ b (p : F.at s w ≡ b) →
          k t (fst b) (subst (λ x → F.Values x t) (cong fst p) (snd w t)) ≡
          subst (λ x → G.Values x t) (cong fst (cong (act s) p)) (snd (send w) t)
        via ._ refl = refl

    module System {P} (b : A.System P) where
      image : B.System P
      B.System.side image p = along (A.System.side b p)
      B.System.agree image p q = cong along (A.System.agree b p q)

      preserves : ∀ h t → k t z (A.solve b h t) ≡ B.solve image h t
      preserves h t = by h (coord? s t)
        where
          initial : ∀ u → s ≡ u → k u z (A.solve b h u) ≡ B.solve image h u
          initial .s refl = trans (cong (k s z) (A.same b h)) (sym (B.same image h))
          by : Dec P → Dec (s ≡ t) → k t z (A.solve b h t) ≡ B.solve image h t
          by (yes p) _ = trans (cong (k t z) (A.applied b h t p))
            (trans (commute (A.System.side b p) t) (sym (B.applied image h t p)))
          by (no m) (yes e) = initial t e
          by (no m) (no n) = trans (cong (k t z) (A.free b h t m n))
            (trans (points t z) (sym (B.free image h t m n)))

module Sections (R : Rules) {V} (eq : Decide V) {X h i j}
    (Γ : Type (Model.Env R eq X) h)
    (A : Family (pull {V = Display.Place R eq X} fst Γ) i)
    (B : Family (pull {V = Display.Place R eq X} fst Γ) j)
    (f : ∀ γ → fst A γ → fst B γ)
    (k : ∀ a γ (u : snd (forget Γ) (fst a) γ) z →
      fst (snd A a γ u z) → fst (snd B a γ u (f γ z)))
    (points : ∀ a γ u z → k a γ u z (basepoint (snd A a γ u z)) ≡ basepoint (snd B a γ u (f γ z))) where
  open Derived R using (funext)
  open Test eq using (active?)
  module F = RulesAt.Context R eq Γ A using (H; AtDim; Whole; value; module Box)
  module G = RulesAt.Context R eq Γ B using (H; AtDim; Whole; value; module Box)
  act : F.Whole → G.Whole
  act (z , a) = (λ γ → f γ (z γ)) , λ p γ u → k p γ u (z γ) (a p γ u)
  at : ∀ t → F.AtDim t → G.AtDim t
  at t (z , a) = (λ γ → f γ (z γ)) , λ α γ u → k (α , act-dim α t) γ u (z γ) (a α γ u)

  module Given (r : Dim X) (φ : Cof X) (a : F.AtDim r) (b : F.Box.Walls r φ a) where
    module RowAt α γ u = Cells.Given.System eq (F.H α γ u) (G.H α γ u) (f γ)
      (λ t → k (α , t) γ u) (λ t → points (α , t) γ u) (act-dim α r) (fst a γ) (snd a α γ u)
      (b α γ u) using (image; preserves)

    walls : G.Box.Walls r φ (at r a)
    walls = RowAt.image
    result = G.Box.fill r φ (at r a) walls
    computes : act (F.Box.fill r φ a b) ≡ result
    computes = cong (fst (at r a) ,_) (funext λ { (α , t) → funext λ γ → funext λ u →
      RowAt.preserves α γ u (active? φ α) t })

-- Give the two inputs one common system of boundary attachments.
-- The two projected boxes and the box of outputs can then be
-- filled independently, even if their tags are higher types.
module Binary (M : Rules) {V} (eq : Decide V) {X h i j k}
    (Γ : Type (Model.Env M eq X) h)
    (A : Family (pull {V = Display.Place M eq X} fst Γ) i)
    (B : Family (pull {V = Display.Place M eq X} fst Γ) j)
    (C : Family (pull {V = Display.Place M eq X} fst Γ) k)
    (f : ∀ γ → fst A γ → fst B γ → fst C γ)
    (g : ∀ a γ (u : snd (forget Γ) (fst a) γ) x y →
      fst (snd A a γ u x) → fst (snd B a γ u y) → fst (snd C a γ u (f γ x y)))
    (points : ∀ a γ u x y → g a γ u x y (basepoint (snd A a γ u x)) (basepoint (snd B a γ u y))
      ≡ basepoint (snd C a γ u (f γ x y))) where
  joint : Family (pull {V = Display.Place M eq X} fst Γ) (i ⊔ j)
  joint = (λ γ → fst A γ × fst B γ) , λ a γ u p →
    paired (snd A a γ u (fst p)) (λ _ → snd B a γ u (snd p))
  module L = Sections M eq Γ joint A (λ _ → fst) (λ _ _ _ _ → fst) (λ _ _ _ _ → refl)
    using (module Given; module G)
  module R = Sections M eq Γ joint B (λ _ → snd) (λ _ _ _ _ → snd) (λ _ _ _ _ → refl)
    using (module Given; module G)
  module Out = Sections M eq Γ joint C (λ γ p → f γ (fst p) (snd p))
    (λ a γ u p d → g a γ u (fst p) (snd p) (fst d) (snd d)) (λ a γ u p → points a γ u (fst p) (snd p))
    using (module F; module G; module Given)
  open Out.F public using (AtDim; module Box)
  combine : L.G.Whole → R.G.Whole → Out.G.Whole
  combine (x , p) (y , q) = (λ γ → f γ (x γ) (y γ)) , λ a γ u →
    g a γ u (x γ) (y γ) (p a γ u) (q a γ u)

  module Given (r : Dim X) (φ : Cof X) (a : AtDim r) (b : Box.Walls r φ a) where
    module First = L.Given r φ a b using (computes; walls; result)
    module Second = R.Given r φ a b using (computes; walls; result)
    module Result = Out.Given r φ a b using (computes; walls; result)
    computes : combine First.result Second.result ≡ Result.result
    computes = trans (sym (cong₂ combine First.computes Second.computes)) Result.computes
