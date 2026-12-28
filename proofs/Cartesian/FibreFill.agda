{-# OPTIONS --safe --without-K #-}

-- A homogeneous box whose type depends on an ambient expression.
-- Reindex an entire attached wall, including the path from the
-- source of the wall to the cap. Pointwise reindexing of its
-- endpoints would lose that path.
module Cartesian.FibreFill where

open import Foundation hiding (At; here)
open import Cartesian.Faces using (Dim; act-dim; act-assoc; Active; restrict; _·_)
open import Cartesian.Decision using (Decide; decided; module Test)
open import Cartesian.Uniform using (world; restrict-side)
open import Cartesian.Pointed using (Type; El; product; Family; specialize; forget; sum)
open import Cartesian.PointedEquality using (module Lines)
open import Cartesian.PointedEquiv using (maps)
open import Cartesian.OpenBox using (module Row)
open import Cartesian.FixedTerms using (module For)
open import Cartesian.Filling using (Composition)
open import Cartesian.CheckSystem using (Cover)
open import Cartesian.SideTerms using (Symbols; module Syntax)
open import Cartesian.SideModel using (Cell; slice; module With)
open import Cartesian.SideFill using (module Interpret)
import Cartesian.FibreRules as RulesOf
open import PathRules using (Rules; module Derived)

module Over (M : Rules) {K T C U L} (index : L → Symbols.Vertex K T) (root : Symbols.Vertex C U)
    {J V level j} (dv : Decide V) (D : With.Model K J V level)
    (B : Family (With.Model.obj D T) j) (f : El (product (With.Model.obj D T) B)) where
  open Syntax C
  module N = Syntax K
  module A = With.Read K J V level M D
  open RulesOf.Over {K} {T} {C} {U} index root renaming (Row to Clause)
  open Test dv using (active?)
  open Derived M using (funext)
  open Composition using (same; on-wall)

  carrier = A.obj T
  local : L → Type J j
  local k = specialize carrier B (A.val (index k))
  cap : (x : El carrier) → El (specialize carrier B x)
  cap (x , a) = fst f x , λ α → snd f α x (a α)

  Result : El carrier → Set j
  Result a = El (specialize carrier B a)
  pack : (a : El carrier) → Result a → El (sum carrier B)
  pack a b = (fst a , fst b) , λ α → snd a α , snd b α

  -- Keep the specified comparison of indices throughout. Equality
  -- of the total pairs alone would allow a different loop in A.
  packed : ∀ {a b} (p : a ≡ b) {x : Result a} {y : Result b} →
    subst Result p x ≡ y → pack a x ≡ pack b y
  packed refl e = cong (pack _) e

  compose : ∀ {a b c} (p : a ≡ b) (q : b ≡ c) {x : Result a} {y : Result b} {z : Result c} →
    subst Result p x ≡ y → subst Result q y ≡ z → subst Result (trans p q) x ≡ z
  compose refl refl e h = trans e h

  -- These are declarations in B(index k), with no extension to
  -- other fibres and no assumption that values form a set.
  record Table (k : L) : Set j where
    field
      val : ∀ {W} → Vertex W → El (local k)
      path : ∀ {W} (e : Edge W) → El (Lines.Path V (local k) (val (ends e false)) (val (ends e true)))
      op : ∀ {W} → Op W → El (maps (local k) (maps (local k) (local k)))
      start : cap (A.val (index k)) ≡ val root

    module W = With C J V (λ _ → j) using (Model; module Model)
    model : W.Model
    W.Model.obj model _ = local k
    W.Model.val model = val
    W.Model.path model = path
    W.Model.op model = op

  module Use (tables : ∀ k → Table k) where
    module Chart k = With.Read C J V (λ _ → j) M (Table.model (tables k)) using (render; computes)
    module At (α : J) where
      X = Cell carrier α
      here : L → X
      here k = slice carrier α (A.val (index k))
      Fibre : X → Set j
      Fibre (x , a) = Σ (fst B x) λ y → fst (snd B α x a y)
      module R (x : X) r =
        Row.AtSource dv (λ _ → snd B α (fst x) (snd x)) r (fst f (fst x)) (snd f α (fst x) (snd x))
          using (Wall; System; module System; read; boundary)
      module F (x : X) = For.Reading M dv (snd B α (fst x) (snd x))
        (fst f (fst x)) (snd f α (fst x) (snd x)) using (solve; compare-systems; module Op; module Aligned)
      private
        module AtRoot (k : L) = Interpret.LocalAt M C dv (Table.model (tables k))
          {U} α (slice (local k) α (cap (A.val (index k)))) using (branch)

      line : ∀ r (b : Clause V) → at r (snd b) ≡ atom root → R.Wall (here (fst b)) r
      line r (k , l) p = AtRoot.branch k r (cong (slice (local k) α) (Table.start (tables k))) l p

      lift : ∀ {x n} → x ≡ A.render {T} α n → ∀ r (b : Clause V) →
        n ≡ N.atom (index (fst b)) → at r (snd b) ≡ atom root → R.Wall x r
      lift e r b p q = subst (λ y → R.Wall y r)
        (sym (trans e (cong (A.render α) p))) (line r b q)

      agree : ∀ {x n r} (e : x ≡ A.render {T} α n) {a b : Clause V} → a ≡ b →
        ∀ p q h k → lift e r a p q ≡ lift e r b h k
      agree {r = r} e {a} refl p q h k = cong₂ (lift e r a)
        (decided (N.compare dv) p h) (decided (compare dv) q k)

      -- Transport commutes with observing the wall at any target.
      restrict-line : ∀ {x y} (d : x ≡ y) r (w : R.Wall y r) t →
        (fst f (fst x) , R.read x r (subst (λ z → R.Wall z r) (sym d) w) t) ≡
          subst Fibre (sym d) (fst (fst w) , snd (fst w) t)
      restrict-line refl r w t = R.boundary _ r w t

      raw : (b : Clause V) → Dim V → Fibre (here (fst b))
      raw (k , l) t = Chart.render k α (at t l)
      boundary : ∀ {x n} (e : x ≡ A.render {T} α n) r (b : Clause V) p q t →
        (fst f (fst x) , R.read x r (lift e r b p q) t) ≡
          subst Fibre (sym (trans e (cong (A.render α) p))) (raw b t)
      boundary e r (k , l) p q t = trans (restrict-line d r (line r (k , l) q) t)
        (cong (subst Fibre (sym d)) (Chart.computes k l α (insert t)))
        where d = trans e (cong (A.render α) p)

      align : ∀ {x n n′ r r′} (e : x ≡ A.render {T} α n) (d : n ≡ n′) → r ≡ r′ →
        ∀ {a b} → a ≡ b → ∀ p q h k t →
        R.read x r (lift e r a p q) t ≡
        R.read x r′ (lift (trans e (cong (A.render α) d)) r′ b h k) t
      align {n = n} {r = r} refl refl refl {a} refl p q h k t =
        cong (λ w → R.read (A.render α n) r w t) (agree {n = n} {r = r} refl {a} refl p q h k)

    -- Abstract over the realization of the index so that changing
    -- it preserves the comparison path as well as the actual value.
    module BoxAt {X φ} (σ : J → X → Dim V) (x : N.Normal X T) (r : Dim X)
        (c : Cover X (Clause X) φ) (ok : Box.Compatible x r c)
        (z : A.Realizes (λ α → N.sub (σ α) x)) where
      open Box.Checked x r c ok using (select; match; attach; agree)
      source = λ α → act-dim (σ α) r
      base = λ α → slice carrier α (fst z)
      module R α = At.R α (base α) (source α) using (System; module System; read)
      module F α = At.F α (base α) using (solve; module Op; module Aligned)
      walls : ∀ α → R.System α (Active φ (σ α))
      R.System.side (walls α) p = At.lift α (snd z α) (source α) (select (σ α) p)
        (match (σ α) p) (attach (σ α) p)
      R.System.agree (walls α) p q = At.agree α (snd z α) (agree (σ α) p q)
        (match (σ α) p) (attach (σ α) p) (match (σ α) q) (attach (σ α) q)

      fill : ∀ α → Dim V → snd (forget (specialize carrier B (fst z))) α (fst (cap (fst z)))
      fill α = F.solve α (walls α) (active? φ (σ α))
      value : Dim X → El (specialize carrier B (fst z))
      value t = fst (cap (fst z)) , λ α → fill α (act-dim (σ α) t)

      initial : value r ≡ cap (fst z)
      initial = cong (fst (cap (fst z)) ,_) (funext λ α → same
        (F.Op.hcom α (active? φ (σ α))) (F.Aligned.aligned α _ (walls α)))

      on-side : ∀ α t p → fill α t ≡ R.read α (R.System.side (walls α) p) t
      on-side α = on-wall (F.Op.hcom α (active? φ (σ α))) (F.Aligned.aligned α _ (walls α))

      path : ∀ α p → base α ≡ At.here α (fst (select (σ α) p))
      path α p = trans (snd z α) (cong (A.render α) (match (σ α) p))
      applied : ∀ α t p → (fst (cap (fst z)) , fill α t) ≡
        subst (At.Fibre α) (sym (path α p)) (At.raw α (select (σ α) p) t)
      applied α t p = trans (cong (fst (cap (fst z)) ,_) (on-side α t p))
        (At.boundary α (snd z α) (source α) (select (σ α) p) (match (σ α) p) (attach (σ α) p) t)

      result : Dim X → El (sum carrier B)
      result t = pack (fst z) (value t)

    module Run {X φ} (σ : J → X → Dim V) (x : N.Normal X T) (r : Dim X)
        (c : Cover X (Clause X) φ) (ok : Box.Compatible x r c) where
      open BoxAt σ x r c ok (A.realize σ x) public

    module Recompute {X Y φ} (σ : J → Y → Dim V) (δ : X → Dim Y) (x : N.Normal X T) (r : Dim X)
        (c : Cover X (Clause X) φ) (ok : Box.Compatible x r c) where
      private
        ρ = λ α → σ α · δ
        y = N.sub δ x
        s = act-dim δ r
        d = Change.shift δ c
        ψ = restrict δ φ
      open Change.Recheck δ x r c ok public using (compatible)
      module Old = Run ρ x r c ok using (result; value)
      index-path : fst (A.realize ρ x) ≡ fst (A.realize σ y)
      index-path = sym (cong fst (A.natural σ δ x))

      -- The recheck need not choose the same evidence for any
      -- guard, endpoint computation, overlap or cap equation.
      module Again (checked : Box.Compatible y s d) where
        module New = Run σ y s d checked using (fill; walls; result; value; initial)
        private
          module Core = BoxAt ρ x r c ok using (value)
          contact = λ α → N.comp (σ α) δ x
          z = A.realize σ y
          module Mid = BoxAt ρ x r c ok (A.realign contact z) using (fill; walls; value)
          module Next = Box.Checked y s d checked using (attach; match)
          module Was = Box.Checked x r c ok using (attach; match)

        compare-fill : ∀ α t → New.fill α t ≡ Mid.fill α t
        compare-fill α = At.F.compare-systems α (slice carrier α (fst z)) (act-assoc (σ α) δ r)
          (New.walls α) (Mid.walls α) (Change.old δ φ (σ α)) (restrict-side δ φ (world V (σ α)))
          (λ t p → At.align α (snd z α) (contact α) (act-assoc (σ α) δ r) (Change.before δ c (σ α) p)
            (Next.match (σ α) p) (Next.attach (σ α) p)
            (Was.match (ρ α) (Change.old δ φ (σ α) p)) (Was.attach (ρ α) (Change.old δ φ (σ α) p)) t)
          (active? ψ (σ α)) (active? φ (ρ α))

        project-value : ∀ t → subst Result index-path (Old.value t) ≡ New.value (act-dim δ t)
        project-value t = trans (back (A.natural σ δ x)) (sym (cong (fst (cap (fst z)) ,_) (funext λ α →
          trans (compare-fill α (act-dim (σ α) (act-dim δ t))) (cong (Mid.fill α) (act-assoc (σ α) δ t)))))
          where
            back : ∀ {u v} (p : u ≡ v) →
              subst Result (sym (cong fst p)) (Core.value v t) ≡ Core.value u t
            back refl = refl

        project-box : ∀ t → Old.result t ≡ New.result (act-dim δ t)
        project-box t = packed index-path {x = Old.value t} (project-value t)

        diagonal : ∀ t → act-dim δ r ≡ act-dim δ t → Old.result t ≡ pack (fst z) (cap (fst z))
        diagonal t e = trans (project-box t) (cong (pack (fst z)) (trans (cong New.value (sym e)) New.initial))
