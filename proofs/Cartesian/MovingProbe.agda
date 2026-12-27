{-# OPTIONS --safe --without-K #-}

-- Probe families varying along the filling coordinate. This
-- combines a higher singular cube with a genuinely noninvertible
-- action on the external names.
module Cartesian.MovingProbe where

open import Foundation
open import Cartesian.Faces using (Dim; act-dim; restrict; _·_)
open import Cartesian.Filling using (Box)
open import Cartesian.Uniform
open import Cartesian.Decision using (Decide)
open import Cartesian.ProbeTypes using (Code; Value; Based; universe; module Model)
open import Cartesian.ProbeTest using (module Test)
open import Cartesian.Presentation using (put; tube)
open import Cartesian.Varying as V using ()
open import Cartesian.Singular using (module Cubes; module Orders)
open import Cartesian.Higher using (Iso; iso)
open import Cartesian.FamilySpace using (module Space)
open import PathRules using (Rules; module Derived)
open Box

module Cubical (R : Rules) {k} (I : Set k) (ends : Bool → I) (shrink : ∀ s → ends false ≡ s)
               (Z : Set) {U} (eq : Decide U) where
  module Vary = V.Model R I ends shrink Z using (Θ; Position; ambient; over; module LineAt; module Across)
  open Vary public using (Θ; Position; ambient; over)
  open Derived R using (funext)
  open Space R I ends shrink using (center; path)
  open Cubes R I ends shrink using (specialize; Shape; origin; contract)
  open Model R eq using (Env; Query; module Realize; module Reindex; pull-code; AnchoredAt; pointwise; localizes; module Classifier; module Codes)

  -- All operations at the same small level, with one larger
  -- level for the classifier.
  Type : Set → (i : Level) → Set (k ⊔ lsuc i)
  Type X i = Θ → Code (Env X) i

  module Realized {X i} (P : Position X) (A : Type X i) where
    module Fixed (a : Θ) = Realize (A a) using (object; laws; local-code; module Problem; module AllRows)
    module L = Vary.LineAt P Fixed.object using (object; module AtPoint)
    open L public using (object)
    at-probe-code : ∀ w t (p : Shape (Names w)) → Code (Query w) i
    at-probe-code w t p = Fixed.local-code (P w t p) w

    module Using (a : Θ) where
      module E = L.AtPoint a using (laws; whole; module Problem)
      module F = Fixed a using (laws; module Problem; module AllRows)
      laws : Laws object
      laws = E.laws F.laws
      all-rows : AnchoredAt (A a) → Kan object
      all-rows s = E.whole (F.AllRows.whole s)
      whole : Based (A a) → Kan object
      whole s = all-rows (pointwise (A a) s)

      module Problem {r φ} (b : Tube object r φ) where
        open E.Problem b using (fixed-tube; solve; realize)
        module H = F.Problem fixed-tube using (Common; Coherent; whole; necessary; from-paths)
        open H public using (Common; Coherent)
        answer : Common → Filler b
        answer m = solve (H.whole m)
        necessary : Filler b → Common
        necessary d = H.necessary (realize d)
        from-paths : Coherent → Filler b
        from-paths d = solve (H.from-paths d)

    -- For each family, filling the moving type is equivalent
    -- to filling the ordinary probe type at a single point.
    open Using center public using (laws; whole; all-rows; module Problem)
    reflect : ∀ a → Kan object → Kan (Fixed.object a)
    reflect a = L.AtPoint.recover a

  module ChangeOf {X Y i} (P : Position X) (Q : Position Y) (A : Type X i) (δ : X → Dim Y) where
    A′ : Type Y i
    A′ a = pull-code δ (A a)
    module L = Realized P A using (object; module Fixed; module Using)
    module N = Realized Q A′ using (object; module Fixed; module Using)
    module F a = Reindex δ (A a) using (conversion; square; module Comparing; module Matched)
    module M = Vary.Across P Q L.Fixed.object N.Fixed.object δ F.conversion using (conversion; module AtPoint)
    open M public using (conversion)

    module Using (a : Θ) where
      module S = M.AtPoint a using (module Natural; preserves; match; filled; module Old; module New)
      module G = F a using (square; module Comparing; module Matched)
      module T = S.Natural G.square
      open T public using (natural-change; module Tubes)

      module Comparing (s : AnchoredAt (A a)) (s′ : AnchoredAt (A′ a)) where
        private
          module Static = G.Comparing s s′ using (module L; module N; stable)
          K = Static.L.whole
          H = Static.N.whole
        stable = S.preserves {K} {H} Static.stable
        substitute = Tubes.substitute {S.Old.whole K} {S.New.whole H} stable
        new-wall = Tubes.on-restricted-wall {S.Old.whole K} {S.New.whole H} stable

      module AllRows (s : AnchoredAt (A a)) = Comparing s (localizes δ (A a) s)
      module Jointly (s : Based (A a)) =
        Comparing (pointwise (A a) s) (pointwise (A′ a) (λ α → s (α · δ)))

      module Related {r φ} {b : Tube L.object r φ} {c} (m : Matches conversion b c)
                     (p : L.Using.Problem.Common a b) where
        module Origin = L.Using.Problem a b using (answer; module H)
        module Target = N.Using.Problem a c using (answer; module H; Common)
        module Fixed = G.Matched (S.match m) p using (pulled; compare)
        pulled : Target.Common
        pulled = Fixed.pulled

        compare : ∀ w {t u} (e : t ≡ u) →
          apply conversion w e (fill (Origin.answer p) (pull δ w) t) ≡
          fill (Target.answer pulled) w u
        compare = S.filled {b = b} {c} (Origin.H.whole p) (Target.H.whole pulled) Fixed.compare

      module WithCommon {r φ} (b : Tube L.object r φ) (p : L.Using.Problem.Common a b) where
        module Step = Related (Tubes.match b) p using (compare; pulled)
        c = Tubes.tube r b
        open Step public using (pulled)
        substitute : ∀ w t →
          apply conversion w {t} refl (fill (L.Using.Problem.answer a b p) (pull δ w) t)
          ≡ fill (N.Using.Problem.answer a c pulled) w t
        substitute w t = Step.compare w {t} refl

        new-wall : ∀ w t l →
          apply conversion w {t} refl (fill (L.Using.Problem.answer a b p) (pull δ w) t)
          ≡ wall (box c w) t l
        new-wall w t l = trans (substitute w t) (on-wall (N.Using.Problem.answer a c pulled) w t l)

    open Using center public using (module Tubes; module WithCommon; module AllRows; module Jointly)

  module Universe {X} (P : Position X) (i : Level) where
    code : Type X (lsuc i)
    code _ = universe (Env X) i
    module U = Realized P code using (object; module Problem; reflect)
    module Local = Classifier {X} i using (classify; module Type; natural-code)

    classify : Type X i → ∀ w t → El U.object w t
    classify = Realized.at-probe-code P

    decode : ∀ w t → El U.object w t → Set (k ⊔ i)
    decode w t g = ∀ p → Value (g p)

    computes : ∀ A w t → decode w t (classify A w t) ≡ El (Realized.object P A) w t
    computes A w t = refl

    -- Recover the entire varying family from a generic code cell.
    -- Only the parameter and valuation cubes are contracted.
    round : ∀ t → Iso (Type X i) (El U.object generic t)
    round t = iso (λ A → classify A generic t) (λ g θ → g origin)
      (λ A → funext λ θ → cong A (path _ θ))
      (λ g → funext λ p → cong g (contract p))
    module Higher t = Orders (round t)

    constant : ∀ (w : World X) {a b : Θ} (e : a ≡ b) (g : Code (Query w) i) →
      subst (λ _ → Code (Query w) i) e g ≡ g
    constant w refl g = refl

    natural-code : ∀ A {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u) →
      res U.object f {t} e (classify A w t) ≡ classify A v u
    natural-code A {w} {v} f {t} {u} e = funext λ p →
      let q = specialize (ren f) p
          a = P w t q
          b = P v u p
      in trans (cong (res Local.Type.object f {t} e) (constant w (path a b) (classify A w t q)))
           (trans (Local.natural-code (A a) f {t} e)
             (cong (λ θ → Local.classify (A θ) v u) (path a b)))

  module CodesAt {X Y} (P : Position X) (Q : Position Y) (δ : X → Dim Y) (i : Level) where
    module L = Universe P i using (classify; code; constant)
    module N = Universe Q i using (classify; module Local)
    module C = ChangeOf P Q L.code δ using (conversion; module F)

    stable : ∀ A w t → apply C.conversion w {t} refl (L.classify A (pull δ w) t) ≡
                        N.classify (ChangeOf.A′ P Q A δ) w t
    stable A w t = funext λ p →
      let v = pull δ w
          a = P v t p
          b = Q w t p
      in trans (cong (apply (C.F.conversion b) w {t} refl)
                     (L.constant v (path a b) (L.classify A v t p)))
           (trans (Codes.stable i δ (A a) w t)
                  (cong (λ θ → N.Local.classify (pull-code δ (A θ)) w t) (path a b)))

  -- Test just the centre of the singular cube. Even if the
  -- supplied fillers are available only at the prescribed pullback
  -- positions, the new ones work at arbitrary positions.
  module Criterion {X i} (P : Position X) (A : Type X i) where
    module Base = Realized P A using (object; all-rows)

    changed : ∀ {Y} → (X → Dim Y) → Type Y i
    changed δ a = pull-code δ (A a)

    Raw : Set (lsuc (i ⊔ k))
    Raw = ∀ {Y} (δ : X → Dim Y) → Kan (Realized.object (over δ P) (changed δ))

    reduce : Raw → Test.Raw R eq (A center)
    reduce K δ = Realized.reflect (over δ P) (changed δ) center (K δ)

    necessary : Raw → AnchoredAt (A center)
    necessary K = Test.Criterion.necessary-all R eq (A center) (reduce K)

    module Build (s : AnchoredAt (A center)) where
      whole : Kan Base.object
      whole = Base.all-rows s

      at-position : ∀ {Y} (δ : X → Dim Y) (Q : Position Y) → Kan (Realized.object Q (changed δ))
      at-position δ Q = Realized.all-rows Q (changed δ) (localizes δ (A center) s)

      all : Raw
      all δ = at-position δ (over δ P)

      module Along {Y} (δ : X → Dim Y) (Q : Position Y) = ChangeOf.AllRows P Q A δ s
        using (stable; substitute; new-wall)
