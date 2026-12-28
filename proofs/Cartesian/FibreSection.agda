{-# OPTIONS --safe --without-K #-}

-- On a generic face of a displayed box, the index itself reduces
-- to the declared vertex. Compare the resulting complete pair,
-- without assuming proof irrelevance for either component.
module Cartesian.FibreSection where

open import Foundation hiding (here)
open import Cartesian.Faces using (Dim; var; act-dim; surface; const; Active; restrict)
open import Cartesian.Decision using (Decide)
open import Cartesian.Uniform using (world; to)
open import Cartesian.Kripke using (carry)
open import Cartesian.CheckSystem using (Cover; one; pick; fixed)
open import Cartesian.Pointed using (Type; El; Family; product)
open import Cartesian.SideTerms using (Symbols; module Syntax)
open import Cartesian.CheckSides using (module Checks)
open import Cartesian.SideModel using (module With; slice)
open import Cartesian.SideFill using (module Interpret)
import Cartesian.SideSection as Single
import Cartesian.FibreRules as RulesOf
import Cartesian.FibreFill as Displayed
open import PathRules using (Rules; module Derived)

module Over (M : Rules) {K T C U L} (index : L → Symbols.Vertex K T) (root : Symbols.Vertex C U)
    {J V level j} (dv : Decide V) (D : With.Model K J V level)
    (B : Family (With.Model.obj D T) j) (f : El (product (With.Model.obj D T) B))
    (tables : ∀ k → Displayed.Over.Table M {K} {T} {C} {U} index root dv D B f k) where
  open Derived M using (funext)
  open Syntax C hiding (along)
  open RulesOf.Over {K} {T} {C} {U} index root
  open Displayed.Over M {K} {T} {C} {U} index root dv D B f
    using (module A; module N; local; cap; pack; Result; compose; packed; module Table; module Use)
  open Use tables using (module At; module Run; module Recompute)
  module Chart k = With.Read C J V (λ _ → j) M (Table.model (tables k)) using (realize)

  private
    A₀ : ∀ {X} → L → N.Normal X T
    A₀ k = N.atom (index k)
    same-root : (Y : Type J j) (u v : El Y) (e : u ≡ v) →
      _≡_ {A = Σ (El Y) λ x → ∀ α → slice Y α x ≡ slice Y α v}
        (u , (λ α → cong (slice Y α) e)) (v , (λ _ → refl))
    same-root Y u _ refl = refl

  module Generic {X φ} (σ : J → X → Dim V) (r : Dim X) (c : Cover X (Row X) φ) (p : Active φ var) where
    private
      module Local (k : L) (l : Line X U) (sel : pick c var p ≡ (k , l))
          (ok : Box.Compatible (A₀ k) r c) (contact : at r l ≡ atom root) where
        module Actual = Run σ (A₀ k) r c ok using (walls; fill; value; on-side; module R)
        module Verified = Box.Checked (A₀ k) r c ok using (select; attach; match)
        entry : Cover X (Line X U) (surface (const true))
        entry = one l
        fits : Checks.Box.Compatible C r (atom root) entry
        fits α _ _ = cong (sub α) contact , refl
        module Reference = Interpret.WithCap M C dv (Table.model (tables k)) σ r (atom root) entry fits
        anchor = cap (A.val (index k))
        at-root = Table.start (tables k)
        module Ref = Reference (anchor , λ α → cong (slice (local k) α) at-root)
        module SingleSide = Single.For.Generic M C dv (Table.model (tables k)) σ r (atom root) entry fits tt

        read : ∀ α t → Actual.fill α t ≡ Ref.fill α t
        read α t = trans (Actual.on-side α t q)
          (trans (cong (λ w → Actual.R.read α w t)
            (At.agree α {n = A₀ k} {r = act-dim (σ α) r} refl e (Verified.match (σ α) q)
              (Verified.attach (σ α) q) refl (trans (sym (project-at (σ α) r l)) (cong (sub (σ α)) contact))))
            (sym (Ref.applied α t tt)))
          where
            q = carry (to (world V (σ α))) φ p
            e : Verified.select (σ α) q ≡ (k , change (σ α) l)
            e = cong (move (σ α)) (trans (fixed c (σ α) p) sel)

        value : ∀ t → Actual.value t ≡ fst (Chart.realize k σ (at t l))
        value t = trans (cong (fst anchor ,_) (funext λ α → read α (act-dim (σ α) t)))
          (trans (cong (λ z → Reference.value z t)
            (same-root (local k) anchor (Table.val (tables k) root) at-root)) (SingleSide.whole t))

      base : N.Normal X T → _
      base x = fst (A.realize σ x)
      on : ∀ x (ok : Box.Compatible x r c) → (b : Row X) → pick c var p ≡ b →
        (e : x ≡ A₀ (fst b)) → at r (snd b) ≡ atom root →
        ∀ t → subst Result (cong base e) (Run.value σ x r c ok t) ≡
          fst (Chart.realize (fst b) σ (at t (snd b)))
      on _ ok (k , l) sel refl h = Local.value k l sel ok h

    chosen = pick c var p
    vertex = A.val (index (fst chosen))
    side : Dim X → Result vertex
    side t = fst (Chart.realize (fst chosen) σ (at t (snd chosen)))

    equation : ∀ x → Box.Compatible x r c → x ≡ A₀ (fst chosen)
    equation x ok = trans (sym (N.unit x)) (fst (ok var p p))
    index-path : ∀ x → Box.Compatible x r c → base x ≡ vertex
    index-path x ok = cong base (equation x ok)
    along : ∀ x (ok : Box.Compatible x r c) t →
      subst Result (index-path x ok) (Run.value σ x r c ok t) ≡ side t
    along x ok = on x ok chosen refl (equation x ok)
      (trans (sym (unit (at r (snd chosen)))) (fst (snd (ok var p p))))

  module After {X Y φ} (σ : J → Y → Dim V) (δ : X → Dim Y) (x : N.Normal X T)
      (r : Dim X) (c : Cover X (Row X) φ) (ok : Box.Compatible x r c)
      (p : Active (restrict δ φ) var) where
    module Was = Recompute σ δ x r c ok
    module New = Generic σ (act-dim δ r) (Change.shift δ c) p
    index-path = trans Was.index-path (New.index-path (N.sub δ x) Was.compatible)
    along : ∀ t → subst Result index-path (Was.Old.value t) ≡ New.side (act-dim δ t)
    along t = compose Was.index-path (New.index-path (N.sub δ x) Was.compatible)
      {x = Was.Old.value t} (Was.Again.project-value Was.compatible t)
      (New.along (N.sub δ x) Was.compatible (act-dim δ t))
    whole : ∀ t → Was.Old.result t ≡ pack New.vertex (New.side (act-dim δ t))
    whole t = packed index-path {x = Was.Old.value t} (along t)
