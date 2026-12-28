{-# OPTIONS --safe --without-K #-}

-- From a checked local system to the actual homogeneous operation
-- on pointed types. No semantic attachment or intersection premise.
module Cartesian.SideFill where

open import Foundation hiding (At)
open import Cartesian.Faces using (Dim; end; bound; Cof; _·_; act-dim; act-assoc; Active; restrict)
open import Cartesian.Decision using (Decide; decided; module Test)
open import Cartesian.Uniform using (world; restrict-side)
open import Cartesian.Pointed using (El; forget)
open import Cartesian.OpenBox using (module Row)
open import Cartesian.FixedTerms using (module For)
open import Cartesian.Filling using (module Composition)
open import Cartesian.CheckSystem using (Cover)
open import Cartesian.Higher using (encode)
import Cartesian.PathSystem as Paths
open import Cartesian.SideTerms using (Symbols; module Syntax)
open import Cartesian.CheckSides using (module Checks)
open import Cartesian.SideModel using (module With; slice)
open import PathRules using (Rules; module Derived)

module Interpret (M : Rules) (S : Symbols) {J V level} (dv : Decide V) (D : With.Model S J V level) where
  open Syntax S hiding (stable; project)
  open Checks S
  open With.Read S J V level M D
  open Test dv using (active?)
  open Derived M using (funext)

  module LocalAt {A} (α : J) (z : Local A α) where
    module R r = Row.AtSource dv (λ _ → snd (obj A) α) r (fst z) (snd z)
      using (System; module System; Wall; read; boundary)
    module F = For.Reading M dv (snd (obj A) α) (fst z) (snd z)
      using (solve; compare-systems; module Op; module Aligned)

    branch : ∀ {n : Normal V A} r → z ≡ render α n → (l : Line V A) → at r l ≡ n → R.Wall r
    branch r e l h = (origin l , (λ t → mark l α (insert t))) ,
      trans (computes l α (insert r)) (trans (cong (render α) h) (sym e))

    -- Uniqueness is invoked on the residual syntax, never on z
    -- or on its path to the interpretation of the cap.
    agree : ∀ {n r} (e : z ≡ render α n) {l k} → l ≡ k →
            (p : at r l ≡ n) (q : at r k ≡ n) → branch r e l p ≡ branch r e k q
    agree {r = r} e {l} refl p q = cong (branch r e l) (decided (compare dv) p q)

    -- Recheck the source and the cap independently. The original
    -- cap contact has to be carried along the reduction of syntax.
    align : ∀ {n n′ r r′} (e : z ≡ render α n) (d : n ≡ n′) → r ≡ r′ →
            ∀ {l k} → l ≡ k → (p : at r l ≡ n) (q : at r′ k ≡ n′) → ∀ t →
            R.read r (branch r e l p) t ≡
            R.read r′ (branch r′ (trans e (cong (render α) d)) k q) t
    align {r = r} e refl refl {l} refl p q t = trans
      (cong (λ w → R.read r w t) (agree {r = r} e {l} refl p q))
      (cong (λ h → R.read r (branch r h l q) t) (sym (right e)))
      where
        right : ∀ {i} {T : Set i} {u v : T} (a : u ≡ v) → trans a refl ≡ a
        right refl = refl

  module WithCap {X A φ} (σ : J → X → Dim V) (r : Dim X) (a : Normal X A)
    (c : Cover X (Line X A) φ) (ok : Box.Compatible r a c) (cap : Realizes (λ α → sub (σ α) a)) where
    open Box.Checked r a c ok using (select; attach; agree)
    module At α = LocalAt {A} α (slice (obj A) α (fst cap))
      using (branch; agree; module R; module F)
    source = λ α → act-dim (σ α) r
    walls : ∀ α → At.R.System α (source α) (Active φ (σ α))
    At.R.System.side (walls α) p =
      At.branch α (source α) (snd cap α) (select (σ α) p) (attach (σ α) p)
    At.R.System.agree (walls α) p q =
      At.agree α (snd cap α) (agree (σ α) p q) (attach (σ α) p) (attach (σ α) q)

    fill : ∀ α → Dim V → snd (forget (obj A)) α (fst (fst cap))
    fill α = At.F.solve α (walls α) (active? φ (σ α))
    value : Dim X → El (obj A)
    value t = fst (fst cap) , λ α → fill α (act-dim (σ α) t)

    initial : value r ≡ fst cap
    initial = cong (fst (fst cap) ,_) (funext λ α → Composition.same
      (At.F.Op.hcom α (active? φ (σ α))) (At.F.Aligned.aligned α _ (walls α)))

    applied : ∀ α t p → fill α t ≡ At.R.read α (source α) (At.R.System.side (walls α) p) t
    applied α = Composition.on-wall (At.F.Op.hcom α (active? φ (σ α)))
      (At.F.Aligned.aligned α _ (walls α))

    boundary : ∀ α t p → (fst (fst cap) , fill α t) ≡ render α (at t (select (σ α) p))
    boundary α t p = trans (cong (fst (fst cap) ,_) (applied α t p))
      (trans (At.R.boundary α (source α) (At.R.System.side (walls α) p) t)
        (computes (select (σ α) p) α (insert t)))

  module Run {X A φ} (σ : J → X → Dim V) (r : Dim X) (a : Normal X A)
      (c : Cover X (Line X A) φ) (ok : Box.Compatible r a c) where
    open WithCap σ r a c ok (realize σ a) public

  -- Compare a second, independent check of the substituted syntax
  -- with specialization of the original. The agreement is for the
  -- full section, including the shared value and the free readings.
  module Recompute {X Y A φ} (σ : J → Y → Dim V) (δ : X → Dim Y) (r : Dim X) (a : Normal X A)
      (c : Cover X (Line X A) φ) (ok : Box.Compatible r a c) where
    private
      ρ = λ α → σ α · δ
      b = sub δ a
      s = act-dim δ r
      d = shift δ c
      ψ = restrict δ φ
    open Change.Recheck δ r a c ok public using (compatible)
    module Old = Run ρ r a c ok using (value; initial)

    module Again (checked : Box.Compatible s b d) where
      module New = Run σ s b d checked using (value; initial; fill; walls; boundary)
      private
        module Core = WithCap ρ r a c ok using (fill; walls; value)
        contact = λ α → comp (σ α) δ a
        cap = realign contact (realize σ b)
        module Mid = WithCap ρ r a c ok cap using (fill; walls; value)
        module Next = Box.Checked s b d checked using (attach; select)
        module Was = Box.Checked r a c ok using (attach; select)

      compare-fill : ∀ α t → New.fill α t ≡ Mid.fill α t
      compare-fill α = LocalAt.F.compare-systems {A} α (origin b , mark b α (σ α)) (act-assoc (σ α) δ r)
        (New.walls α) (Mid.walls α) (Change.old δ φ (σ α)) (restrict-side δ φ (world V (σ α)))
        (λ t p → LocalAt.align {A} α (origin b , mark b α (σ α))
          (computes b α (σ α)) (contact α) (act-assoc (σ α) δ r) (Change.before δ c (σ α) p)
          (Next.attach (σ α) p) (Was.attach (ρ α) (Change.old δ φ (σ α) p)) t)
        (active? ψ (σ α)) (active? φ (ρ α))

      project : ∀ t → Old.value t ≡ New.value (act-dim δ t)
      project t = sym (trans (cong (origin b ,_) (funext λ α → trans
        (compare-fill α (act-dim (σ α) (act-dim δ t))) (cong (Mid.fill α) (act-assoc (σ α) δ t))))
        (cong (λ z → Core.value z t) (natural σ δ a)))

      diagonal : ∀ t → act-dim δ r ≡ act-dim δ t → Old.value t ≡ fst (realize σ b)
      diagonal t e = trans (project t) (trans (cong New.value (sym e)) New.initial)

  -- Specializing a whole side to an edge recovers the path with
  -- both endpoint identifications. Agreement on cells alone would
  -- not imply this, even for a path from a type to itself.
  module Recover {X A φ} (σ : J → X → Dim V) (e : Edge A)
      (c : Cover X (Line X A) φ) (ok : Box.Compatible (end false) (atom (ends e false)) c) where
    a = val (ends e false)
    b = val (ends e true)
    module E = Paths.Edge M V (obj A) a using (read; complete; module E)
    module F = Run σ (end false) (atom (ends e false)) c ok using (applied; fill; module At)
    module C = Box.Checked (end false) (atom (ends e false)) c ok using (select; attach)
    Present : Set
    Present = ∀ α → Σ (Active φ (σ α)) (λ p → C.select (σ α) p ≡ neutral e (bound tt))

    module Full (present : Present) where
      entire : F.fill ≡ E.read b (path e)
      entire = funext λ α → funext λ t →
        let p , h = present α in trans (F.applied α t p)
          (cong (λ w → F.At.R.read α (end false) w t)
            (F.At.agree α {r = end false} refl h (C.attach (σ α) p) refl))
      evidence = E.complete b (path e) F.fill entire
      recovered = encode (E.E.classify a b) ((fst a , F.fill) , fst evidence)
      classified : recovered ≡ path e
      classified = snd evidence
