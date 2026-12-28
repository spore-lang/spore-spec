{-# OPTIONS --safe --without-K #-}

-- A guard known at the generic point supplies a *single* side at
-- all probes. Recover that section with its shared representative.
-- Independent pointwise equalities would not suffice.
module Cartesian.SideSection where

open import Foundation
open import Cartesian.Faces using (Dim; var; _·_; act-dim; lift; Active; _+ᵈ_)
open import Cartesian.Decision using (Decide; decided)
open import Cartesian.Uniform using (world; to)
open import Cartesian.Kripke using (carry)
open import Cartesian.CheckSystem using (Cover; pick; fixed)
open import Cartesian.SideTerms using (Symbols; module Syntax)
open import Cartesian.CheckSides using (module Checks)
open import Cartesian.SideModel using (module With; slice)
open import Cartesian.SideFill using (module Interpret)
open import PathRules using (Rules; module Derived)

module For (M : Rules) (S : Symbols) {J V level} (dv : Decide V) (D : With.Model S J V level) where
  open Derived M using (funext)
  open Syntax S
  open Checks S
  open With.Read S J V level M D
  open Interpret M S dv D using (module LocalAt; module WithCap; module Run)
  private
    variable
      X : Set
      A : Sort

    cancel : ∀ {i} {T : Set i} {x y z : T} (p : x ≡ y) (q : y ≡ z) →
      trans p (trans q (sym (trans p q))) ≡ refl
    cancel refl refl = refl

    -- Evaluate the whole original line. Marking it after changing
    -- the syntax can change the chosen representative; retain the
    -- comparison of the contacts in the Realizes proof.
    back : (σ : J → X → Dim V) (r : Dim X) (l : Line X A)
      (τ : J → ⊤ +ᵈ X → Dim V) → (λ α → σ α · insert r) ≡ τ →
      (e : ∀ α → sub (τ α) l ≡ sub (σ α) (at r l)) →
      realign e (realize τ l) ≡ realize σ (at r l)
    back σ r l _ refl e = trans
      (cong (realign e) (sym (natural σ (insert r) l)))
      (cong (_ ,_) (funext λ α → undo (computes (at r l) α (σ α)) (comp (σ α) (insert r) l) (e α)))
      where
        undo : ∀ {α n m} {x : Local _ α} (p : x ≡ render α n) (u : n ≡ m) (v : m ≡ n) →
          trans (trans p (cong (render α) u)) (cong (render α) v) ≡ p
        undo refl refl v = cong (cong (render _)) (decided (compare dv) v refl)

  module Whole {A} (α : J) where
    module Curve = AtProbes (λ (_ : Dim V) → α)
    module LocalWall (r : Dim V) (z : Local A α) {n} (e : z ≡ render α n) where
      open LocalAt {A} α z using (branch; module R)
      wall : ∀ {u} → Curve.Realizes u → u r ≡ n → R.Wall r
      wall (g , h) p = g , trans (h r) (trans (cong (render α) p) (sym e))

      push : ∀ {u v : Dim V → Normal V A} (f : ∀ t → u t ≡ v t) (b : Curve.Realizes u) p q →
        wall b p ≡ wall (Curve.realign f b) q
      push f (g , h) p q = cong (g ,_) (step (h r) (f r) p q)
        where
          step : ∀ {x y k} (d : x ≡ render α y) (b : y ≡ k) (p : y ≡ n) (q : k ≡ n) →
            trans d (trans (cong (render α) p) (sym e)) ≡
            trans (trans d (cong (render α) b)) (trans (cong (render α) q) (sym e))
          step refl refl p q = cong (λ s → trans (cong (render α) s) (sym e))
            (decided (compare dv) p q)

      line : ∀ (σ : X → Dim V) (l : Line X A) p q → branch r e (change σ l) p ≡
        wall (Curve.realize (λ t → insert t · lift σ) l) q
      line σ l p q = trans (push f (Curve.realize insert (change σ l)) p q)
        (cong (λ b → wall b q) (Curve.natural insert (lift σ) l))
        where f = λ t → comp (insert t) (lift σ) l

  module Face {X A φ} (σ : J → X → Dim V) (r : Dim X) (c : Cover X (Line X A) φ)
              (l : Line X A) where
    Present = ∀ α → Σ (Active φ (σ α)) λ p → change (σ α) (pick c (σ α) p) ≡ change (σ α) l
    private
      -- Follow the filling coordinate at a single probe, or choose
      -- one target expression and consider all probes together.
      row = λ α t → insert t · lift (σ α)
      at-target = λ t α → row α (act-dim (σ α) t)
      via : ∀ t → (λ α → σ α · insert t) ≡ at-target t
      via t = funext λ α → funext (insert-square (σ α) t)
      change-at : ∀ t α → sub (at-target t α) l ≡ sub (σ α) (at t l)
      change-at t α = sym (trans (project-at (σ α) t l)
        (comp (insert (act-dim (σ α) t)) (lift (σ α)) l))
      section = λ t → realign (change-at t) (realize (at-target t) l)
      projects : ∀ t → section t ≡ realize σ (at t l)
      projects t = back σ t l (at-target t) (via t) (change-at t)

    module From (ok : Box.Compatible r (at r l) c) (present : Present) where
      module C = Box.Checked r (at r l) c ok using (select; attach)
      module Direct = WithCap σ r (at r l) c ok (section r)
      module Actual = Run σ r (at r l) c ok using (value)
      private
        module Local (α : J) where
          s = act-dim (σ α) r
          my-cap = slice (obj A) α (fst (section r))
          e = snd (section r) α
          module W = Whole.LocalWall α s my-cap e using (line)
          module R = Direct.At.R α s using (module System)
          p = fst (present α)
          h = sym (project-at (σ α) r l)

          -- Both contacts now follow *the same path*, so it
          -- cancels against its inverse, even for a nontrivial loop.
          contact : R.System.side (Direct.walls α) p ≡
            ((origin l , (λ t → mark l α (row α t))) , refl)
          contact = trans (Direct.At.agree α e (snd (present α)) (C.attach (σ α) p) h)
            (trans (W.line (σ α) l h (change-at r α))
              (cong (_ ,_) (cancel (computes l α (row α s)) (cong (render α) (change-at r α)))))

          reading : ∀ t → Direct.fill α t ≡ mark l α (row α t)
          reading t = trans (Direct.applied α t p)
            (cong (λ b → Direct.At.R.read α s b t) contact)

      module Choose = WithCap σ r (at r l) c ok using (value)
      whole : ∀ t → Actual.value t ≡ fst (realize σ (at t l))
      whole t = trans (cong (λ cap → Choose.value cap t) (sym (projects r)))
        (trans (cong (origin l ,_) (funext λ α → Local.reading α (act-dim (σ α) t)))
          (cong fst (projects t)))

    result : ∀ a (ok : Box.Compatible r a c) → Present → at r l ≡ a →
      ∀ t → Run.value σ r a c ok t ≡ fst (realize σ (at t l))
    result _ ok p refl = From.whole ok p

  -- A proof at fresh coordinates remains a proof selecting the
  -- same branch at all probes. No global side data are required.
  module Generic {X A φ} (σ : J → X → Dim V) (r : Dim X) (a : Normal X A)
      (c : Cover X (Line X A) φ) (ok : Box.Compatible r a c) (p : Active φ var) where
    selected = pick c var p
    private
      module F = Face σ r c selected
      present : F.Present
      present α = carry (to (world V (σ α))) φ p , cong (change (σ α)) (fixed c (σ α) p)
      start : at r selected ≡ a
      start = trans (sym (unit (at r selected))) (trans (fst (ok var p p)) (unit a))

    whole : ∀ t → Run.value σ r a c ok t ≡ fst (realize σ (at t selected))
    whole = F.result a ok present start

  -- This includes a face that becomes true only on substituting
  -- δ. It compares actual elements of the type, not just cells.
  module After {X Y A φ} (σ : J → Y → Dim V) (δ : X → Dim Y) (r : Dim X) (a : Normal X A)
      (c : Cover X (Line X A) φ) (ok : Box.Compatible r a c)
      (p : Active (Cartesian.Faces.restrict δ φ) var) where
    module Recheck = Interpret.Recompute M S dv D σ δ r a c ok
    module Shifted = Generic σ (act-dim δ r) (sub δ a) (shift δ c) Recheck.compatible p
    whole : ∀ t → Recheck.Old.value t ≡ fst (realize σ (at (act-dim δ t) Shifted.selected))
    whole t = trans (Recheck.Again.project Recheck.compatible t) (Shifted.whole (act-dim δ t))
