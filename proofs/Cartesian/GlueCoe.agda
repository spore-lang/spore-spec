{-# OPTIONS --safe --without-K #-}

-- Glue varying along a Cartesian name. Use Throughout at a fresh
-- name, not just the two endpoints. Reconstruct all three steps of
-- D-glue and compare them with coercion in the resulting code.
module Cartesian.GlueCoe where

open import Foundation
open import Cartesian.Faces using (Cof; Dim; Active; Throughout; merge; lift; _+ᵈ_; at-coordinate)
open import Cartesian.Filling using (Box; Composition)
open import Cartesian.Decision using (Decide; module Test; under; or?)
open import Cartesian.Pointed using (Pointed; basepoint)
open import Cartesian.PointedComposition using (module Operations)
open import Cartesian.PointedGlue using (Univalence; module Row)
open import Cartesian.GlueCorrection using (module Target)
open Box
open Composition using (fill; same; on-wall)

module Face {V} (eq : Decide V) {X} (φ : Cof (⊤ +ᵈ X)) (σ : X → Dim V) where
  open Test eq using (coord?; active?)
  P = λ t → Active φ (merge (λ _ → t) σ)
  α : ∀ t → Dec (P t)
  α t = active? φ (merge (λ _ → t) σ)
  D = Throughout φ σ
  δ : Dec D
  δ = Test.active? (under eq) φ (lift σ)
  all : ∀ t → D → P t
  all t = at-coordinate φ (λ _ → t) σ

  module Line {i} (u : Univalence i) {Z : Set i} (K : Dim V → Z → Pointed i) (z : Z)
      (side : ∀ t → P t → Row.Clause V (K t)) (agrees : ∀ t p q → side t p ≡ side t q) where
    module S t = Row.With.Face V (K t) u (side t) using (select; active; selected)
    N : ∀ t → Row.Normal V (K t)
    N t = S.select t (α t)
    H = λ t → fst (N t) z
    X₀ = λ t → fst (H t)
    B = λ t → K t z
    f : ∀ t → X₀ t → fst (B t)
    f t = Row.project V (K t) (N t) z

    -- This identifies the whole moving presentation, even for
    -- nonconstant types or nontrivial equivalences on the face.
    local : ∀ d t → Row.attach V (K t) (N t) ≡ side t (all t d)
    local d t = S.active t (agrees t) (α t) (all t d)
    Former : D → Dim V → Pointed i
    Former d t = fst (Row.With.normal V (K t) u (side t (all t d))) z
    comparison : ∀ d t → Former d t ≡ H t
    comparison d t = cong (λ c → fst c z) (S.selected t (agrees t) (α t) (all t d))

    module T = Operations.Along eq H using (coe; initial; free)
    module Base = Operations.Along.With eq B δ using (com; unconstrained)

    module From (r : Dim V) (a : X₀ r) where
      -- On δ every H(t) is the local type above. Form the base
      -- composition with only these projected local coercions.
      v : D → ∀ t → X₀ t
      v d t = subst fst (comparison d t) (Operations.Along.coe eq (Former d) r t
        (subst fst (sym (comparison d r)) a))
      restricts : ∀ d t → v d t ≡ T.coe r t a
      restricts d t = Operations.natural eq {F = Former d} {G = H} (comparison d) r t a
      input : Box (λ t → fst (B t)) D r
      cap input = f r a
      wall input t d = f t (v d t)
      attach input d = cong (f r) (trans (restricts d r) (T.initial r a))
      agree input t p q = cong (f t) (trans (restricts p t) (sym (restricts q t)))

      b : ∀ t → fst (B t)
      b = fill Base.com input
      E = λ t → D ⊎ (r ≡ t)
      ε : ∀ t → Dec (E t)
      ε t = or? δ (coord? r t)
      g : ∀ t → E t → X₀ t
      g t (inl d) = v d t
      g t (inr p) = subst X₀ p a

      prescribed : ∀ t p → T.coe r t a ≡ g t p
      prescribed t (inl d) = sym (restricts d t)
      prescribed .r (inr refl) = T.initial r a
      coincide : ∀ t p q → g t p ≡ g t q
      coincide t p q = trans (sym (prescribed t p)) (prescribed t q)
      hit : ∀ t p → f t (g t p) ≡ b t
      hit t (inl d) = sym (on-wall Base.com input t d)
      hit .r (inr refl) = sym (same Base.com input)

      -- Extend in the actual internal fibre, correct in B, glue.
      module C t = Target eq u (K t) z (side t) (ε t) (or? (α t) (ε t))
        using (on-side; free; module Result)
      module Result t = C.Result t (α t) (b t) (g t) (coincide t) (hit t)
        using (answer; projects)
      answer : ∀ t → X₀ t
      answer = Result.answer

      computes : ∀ t → answer t ≡ T.coe r t a
      computes t = proof (ε t)
        where
          proof : Dec (E t) → answer t ≡ T.coe r t a
          proof (yes p) = trans (C.on-side t (α t) (b t) (g t) (coincide t) (hit t) p)
            (sym (prescribed t p))
          proof (no n) = trans (C.free t (α t) (b t) (g t) (coincide t) (hit t) n
            (Base.unconstrained input t (n ∘ inl) (n ∘ inr)))
            (sym (T.free r t a (n ∘ inr)))

      diagonal : answer r ≡ a
      diagonal = trans (computes r) (T.initial r a)
      throughout : ∀ d t → answer t ≡ v d t
      throughout d t = trans (computes t) (sym (restricts d t))
