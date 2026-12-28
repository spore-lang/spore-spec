{-# OPTIONS --safe --without-K #-}

-- Homogeneous composition of a glued type. Add the image of the
-- local fill to the projected box, even when the given equivalence
-- does not commute with homogeneous composition.
module Cartesian.GlueFixed where

open import Foundation
open import Cartesian.Faces using (Dim)
open import Cartesian.Filling using (Box; Composition)
open import Cartesian.Decision using (Decide)
open import Cartesian.Pointed using (Pointed)
open import Cartesian.PointedComposition using (module Operations)
open import Cartesian.PointedGlue using (Univalence; module Row)
open Box
open Composition

module For {V} (eq : Decide V) {i} (u : Univalence i) {Z : Set i} (K : Z → Pointed i)
           (z : Z) {P Q : Set} (side : P → Row.Clause V K) (β : Dec Q) where
  open Operations eq using (module Fixed)
  module D = Row.With.Face V K u side using (select; inspect; insert; eta)
  module B = Fixed (K z) using (hcom; stable)
  module AtFace (α : Dec P) where
    G = fst (D.select α) z
    module T = Fixed G using (System; hcom)
    f : fst G → fst (K z)
    f = Row.project V K (D.select α) z

    module AtBox {r} (b : T.System Q r) where
      v : Dim V → fst G
      v = fill (T.hcom β) b

      -- On the overlap both walls are f(u). No preservation
      -- axiom for f and no equality of arbitrary parallel paths.
      projected : Box (λ _ → fst (K z)) (Q ⊎ P) r
      cap projected = f (cap b)
      wall projected t (inl q) = f (wall b t q)
      wall projected t (inr p) = f (v t)
      attach projected (inl q) = cong f (attach b q)
      attach projected (inr p) = cong f (same (T.hcom β) b)
      agree projected t (inl q) (inl q′) = cong f (agree b t q q′)
      agree projected t (inl q) (inr p) = cong f (sym (on-wall (T.hcom β) b t q))
      agree projected t (inr p) (inl q) = cong f (on-wall (T.hcom β) b t q)
      agree projected t (inr p) (inr p′) = refl

      base : Dec (Q ⊎ P) → Dim V → fst (K z)
      base d = fill (B.hcom d) projected

      active : ∀ p d t → f (v t) ≡ base d t
      active p d t = sym (on-wall (B.hcom d) projected t (inr p))

  open AtFace using (G; f; module AtBox)
  open AtBox using (v; projected; base; active)

  -- Eliminate the decision itself. Off the face projection is
  -- the identity. Only there is it safe to drop the extra wall.
  matches : ∀ α {r} (b : Fixed.System (G α) Q r) d t → f α (v α b t) ≡ base α b d t
  matches (yes p) b = active (yes p) b p
  matches (no n) b d = B.stable b (projected (no n) b) inl
    (λ { (inl q) → q ; (inr p) → abort (n p) }) refl (λ _ _ → refl) β d

  module Result (α : Dec P) {r} (b : Fixed.System (G α) Q r) (d : Dec (Q ⊎ P)) (t : Dim V) where
    value = base α b d t
    partial = D.inspect α (z , value) (v α b t , matches α b d t)
    glued = D.insert α (z , value) partial
    -- Includes the attachment in B, not just its first projection.
    computes : glued ≡ (v α b t , matches α b d t)
    computes = D.eta α (z , value) (v α b t , matches α b d t)
