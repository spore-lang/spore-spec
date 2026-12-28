{-# OPTIONS --safe --without-K --two-level #-}

-- Evaluate the unresolved redexes of a typed side directly and
-- compare with specialization of the compiled residual term.
module Cartesian.SideInterpretation where

open import Foundation hiding (cast)
open import Task.Tree using (Signature; Command)
open import Purity.Lattice using (pure)
open import Cartesian.Faces using (Dim; end; var; bound; free; _+ᵈ_; act-dim; _·_; Cof; Active; merge; restrict)
open import Cartesian.Decision using (Decide)
open import Cartesian.CheckSystem using (pick)
open import Cartesian.CheckSides using (module Checks)
open import Cartesian.SideTerms using (Symbols; module Syntax)
open import Cartesian.SideSyntax using (module Source)
open import Cartesian.SideModel using (module With; slice; binary)
open import Cartesian.SideFill using (module Interpret)
import Cartesian.SideSection as Sections
open import Cartesian.ObserverSyntax using (module Language; line)
import Cartesian.ObserverModel as Sem
open import Cartesian.OpenProducts using (evaluate)
open import Cartesian.Paired using (l; L; left; Section)
open import Cartesian.Pointed using (El; specialize; Type)
open import Cartesian.PointedEquality using (module Based; module Lines)
open import Cartesian.PointedGlue using (Univalence)
open import Cartesian.Container using (IsSet)
open import PathRules using (Rules; module Derived)
open import Cartesian.PathSystem using (module Edge)
import Cartesian.PointedEquiv as Functions

module For (M : Rules) (S : Signature) (s : IsSet (Command S)) (J V : Set)
           (u : ∀ {i} → Univalence i) where
  open Language S hiding (El; funext)
  open Derived M using (funext)
  open Sem.For M S s J V u using (Env; ty; term; computation)

  module Coefficients {K level g} {Γ : Ctx g} (D : Source.Scope S K level Γ)
              (γ : El (left (Env Γ))) where
    open Syntax K hiding (atom)
    open Source.In S K level D
    open Checks K
    private
      variable
        T : Sort
        X : Set
        φ : Cof X

    TmType : Ty Γ i → Type J i
    TmType A = specialize (left (Env Γ)) (L (ty A)) γ
    eval : ∀ {i} {A : Ty Γ i} → Tm Γ pure A → El (TmType A)
    eval {A = A} t = evaluate (left (Env Γ)) (L (ty A)) (l (term t)) γ
    convert-term : ∀ {i} {A : Ty Γ i} {a b : Tm Γ pure A} → a ≃ b → eval a ≡ eval b
    convert-term {A = A} e = cong (λ x → evaluate (left (Env Γ)) (L (ty A)) (l x) γ) (computation e)

    module W = With K J V level using (Model; module Model; module Read)
    model : W.Model
    W.Model.obj model T = TmType (type T)
    W.Model.val model a = eval (value a)
    W.Model.path model e = eval (path e)
    W.Model.op model f = eval (op f)

    module R = W.Read M model using (Local; render; combine; computes; origin; realize; natural)
    private
      project-value : (v w : Vertex T) → ∀ α → El (Lines.Path V (TmType (type T))
        (eval (value v)) (eval (value w))) → Dim V → R.Local T α
      project-value {T} v w α p d = slice (TmType (type T)) α
        (Based.Lines.value (TmType (type T)) (eval (value v)) V (eval (value w)) p d)
      at-edge : (e : Edge T) → ∀ α → El (Lines.Path V (TmType (type T))
        (eval (value (ends e false))) (eval (value (ends e true)))) → Dim V → R.Local T α
      at-edge e = project-value (ends e false) (ends e true)

      constant : (v : Vertex T) → ∀ α d → project-value v v α (eval (same line (value v))) d ≡
        R.render α (Syntax.atom v)
      constant v α (end false) = refl
      constant v α (end true) = refl
      constant v α (var _) = refl

      at-canonical : (e : Edge T) → ∀ α d →
        at-edge e α (eval (path e)) d ≡ R.render α (project e d)
      at-canonical e α (end false) = refl
      at-canonical e α (end true) = refl
      at-canonical e α (var _) = refl

    -- This evaluator uses the original expressions, not their symbols'
    -- chosen representatives. Dimension beta extends the environment.
    direct : Expr X T → ∀ α → (X → Dim V) → R.Local T α
    direct {T = T} (leaf _ a _) α σ = slice (TmType (type T)) α (eval a)
    direct (at-path e p _ d) α σ = at-edge e α (eval p) (act-dim σ d)
    direct (at-refl v p _ d) α σ = project-value v v α (eval p) (act-dim σ d)
    direct {T = T} (call-op f t _ a b) α σ = binary
      (TmType (type (dom f))) (TmType (type (arg f))) (TmType (type T))
      (eval t) α (direct a α σ) (direct b α σ)
    direct (beta a δ) α σ = direct a α (σ · δ)

    preserves : (a : Expr X T) → ∀ α σ → direct a α σ ≡ R.render α (sub σ (normal a))
    preserves {T = T} (leaf v a p) α σ = cong (slice (TmType (type T)) α) (convert-term p)
    preserves (at-path e p h d) α σ = trans
      (cong (λ q → at-edge e α q (act-dim σ d)) (convert-term h))
      (trans (at-canonical e α (act-dim σ d)) (cong (R.render α) (sym (sub-project σ e d))))
    preserves (at-refl v p h d) α σ = trans
      (cong (λ q → project-value v v α q (act-dim σ d)) (convert-term h)) (constant v α (act-dim σ d))
    preserves {T = T} (call-op f t h a b) α σ = trans
      (cong (λ k → binary (TmType (type (dom f))) (TmType (type (arg f))) (TmType (type T))
        k α (direct a α σ) (direct b α σ)) (convert-term h))
      (cong₂ (R.combine f α) (preserves a α σ) (preserves b α σ))
    preserves (beta a δ) α σ = trans (preserves a α (σ · δ))
      (cong (R.render α) (sym (comp σ δ (normal a))))

    -- Independently evaluate an entire section. This uses the
    -- supplied terms, not their conversion proofs or residual forms.
    -- Even at the far end, keep the path connecting the shared values.
    private
      whole-line : (v w : Vertex T) → (J → Dim V) → El (Lines.Path V (TmType (type T))
        (eval (value v)) (eval (value w))) → El (TmType (type T))
      whole-line {T} v w d p = fst (eval (value v)) ,
        λ α → Edge.read M V (TmType (type T)) (eval (value v)) (eval (value w)) p α (d α)

      act : (f : Op T) →
        El (TmType (maps (type (dom f)) (maps (type (arg f)) (type T)))) →
        El (TmType (type (dom f))) → El (TmType (type (arg f))) → El (TmType (type T))
      act {T} f h x y =
        Functions.apply Q C (Functions.apply P (Functions.maps Q C) h x) y
        where
          P = TmType (type (dom f))
          Q = TmType (type (arg f))
          C = TmType (type T)

    section : (J → X → Dim V) → Expr X T → El (TmType (type T))
    section σ (leaf _ a _) = eval a
    section σ (at-path e p _ d) =
      whole-line (ends e false) (ends e true) (λ α → act-dim (σ α) d) (eval p)
    section σ (at-refl v p _ d) = whole-line v v (λ α → act-dim (σ α) d) (eval p)
    section σ (call-op f t _ x y) = act f (eval t) (section σ x) (section σ y)
    section σ (beta a δ) = section (λ α → σ α · δ) a

    private
      canonical-edge : (σ : J → X → Dim V) (e : Edge T) (d : Dim X) →
        whole-line (ends e false) (ends e true) (λ α → act-dim (σ α) d) (eval (path e)) ≡
        fst (R.realize σ (project e d))
      canonical-edge σ e (end false) = refl
      canonical-edge {T = T} σ e (end true) = Edge.target M V (TmType (type T))
        (eval (value (ends e false))) (eval (value (ends e true))) (eval (path e))
      canonical-edge σ e (var _) = refl

      canonical-same : (v : Vertex T) (d : J → Dim V) →
        whole-line v v d (eval (same line (value v))) ≡ eval (value v)
      canonical-same {T} v d = cong (_ ,_) (funext λ α → local α (d α))
        where
          x = eval (value v)
          local : ∀ α t → Edge.read M V (TmType (type T)) x x (eval (same line (value v))) α t ≡ snd x α
          local α (end false) = refl
          local α (end true) = refl
          local α (var _) = refl

    correct : (σ : J → X → Dim V) (a : Expr X T) →
      section σ a ≡ fst (R.realize σ (normal a))
    correct σ (leaf _ a h) = convert-term h
    correct σ (at-path e p h d) = trans (cong (whole-line (ends e false) (ends e true)
      (λ α → act-dim (σ α) d)) (convert-term h)) (canonical-edge σ e d)
    correct σ (at-refl v p h d) = trans (cong (whole-line v v (λ α → act-dim (σ α) d))
      (convert-term h)) (canonical-same v (λ α → act-dim (σ α) d))
    correct σ (call-op f t h x y) = trans
      (cong (λ g → act f g (section σ x) (section σ y)) (convert-term h))
      (cong₂ (act f (eval (op f))) (correct σ x) (correct σ y))
    correct σ (beta a δ) = trans (correct (λ α → σ α · δ) a) (sym (cong fst (R.natural σ δ (normal a))))

    slice-section : (σ : J → X → Dim V) (a : Expr X T) (α : J) →
      slice (TmType (type T)) α (section σ a) ≡ direct a α (σ α)
    slice-section {T = T} σ a α = trans (cong (slice (TmType (type T)) α) (correct σ a))
      (trans (R.computes (normal a) α (σ α)) (sym (preserves a α (σ α))))

    -- Changing to an endpoint may change the chosen representative
    -- of the shared value. Its comparison is the actual path.
    private
      start : (e : Edge T) → ∀ (d : Dim X) →
        R.origin (project e d) ≡ fst (eval (value (ends e false)))
      start e (end false) = refl
      start e (end true) = sym (fst (eval (path e)))
      start e (var _) = refl
      reindexed : ∀ {Y} (δ : X → Dim Y) (n : Normal X T) → R.origin (sub δ n) ≡ R.origin n
      reindexed δ (Syntax.atom v) = refl
      reindexed δ (neutral e x) = start e (δ x)
      reindexed δ (node f a b) = cong₂ (fst (eval (op f))) (reindexed δ a) (reindexed δ b)

    shared : (a : Expr X T) → R.origin (normal a) ≡ fst (eval (reference a))
    shared (leaf _ _ _) = refl
    shared (at-path e _ _ d) = start e d
    shared (at-refl v _ _ _) = refl
    shared (call-op f _ _ a b) = cong₂ (fst (eval (op f))) (shared a) (shared b)
    shared (beta a δ) = trans (reindexed δ (normal a)) (shared a)

    read : Sides X T φ → ∀ α (σ : X → Dim V) → Active φ σ → Dim V → R.Local T α
    read empty _ _ ()
    read (on e) α σ _ t = direct e α (merge (λ _ → t) σ)
    read (append b c) α σ (inl p) t = read b α σ p t
    read (append b c) α σ (inr q) t = read c α σ q t

    specializes : (w : Sides X T φ) → ∀ α σ p t → read w α σ p t ≡
      R.render α (at t (change σ (pick (compile w) σ p)))
    specializes empty _ _ ()
    specializes (on e) α σ p t = trans (preserves e α _)
      (cong (R.render α) (sym (specialize-line σ t (normal e))))
    specializes (append b c) α σ (inl p) t = specializes b α σ p t
    specializes (append b c) α σ (inr q) t = specializes c α σ q t

    module Along {X Y} (σ : J → Y → Dim V) (δ : X → Dim Y) where
      -- Substitute the coordinate and all free dimensions directly
      -- into the source side, before running any residual operation.
      wall : Dim X → Expr (⊤ +ᵈ X) T → El (TmType (type T))
      wall t = section (λ α → σ α · merge (λ _ → act-dim δ t) δ)

      computes : (t : Dim X) (e : Expr (⊤ +ᵈ X) T) → wall t e ≡
        fst (R.realize σ (at (act-dim δ t) (change δ (normal e))))
      computes t e = trans (correct (λ α → σ α · θ) e) (sym (trans
        (cong (λ b → fst (R.realize σ b)) (specialize-line δ (act-dim δ t) (normal e)))
        (cong fst (R.natural σ θ (normal e)))))
        where θ = merge (λ _ → act-dim δ t) δ

      rhs : ∀ {φ} (w : Sides X T φ) → Active (restrict δ φ) var → Dim X → El (TmType (type T))
      rhs empty ()
      rhs (on e) _ t = wall t e
      rhs (append b c) (inl p) = rhs b p
      rhs (append b c) (inr q) = rhs c q

      chosen : ∀ {φ} (w : Sides X T φ) p t → rhs w p t ≡
        fst (R.realize σ (at (act-dim δ t) (pick (shift δ (compile w)) var p)))
      chosen empty ()
      chosen (on e) p t = computes t e
      chosen (append b c) (inl p) t = chosen b p t
      chosen (append b c) (inr q) t = chosen c q t

    module Fill (dv : Decide V) {X T φ} (σ : J → X → Dim V) (r : Dim X)
        (a : Expr X T) (w : Sides X T φ) (ok : Check.Valid r a w) where
      module F = Interpret.Run M K dv model σ r (normal a) (compile w) ok
        using (value; initial; boundary; fill; walls)
      module C = Box.Checked r (normal a) (compile w) ok using (select)
      at-cap : F.value r ≡ section σ a
      at-cap = trans F.initial (sym (correct σ a))
      initial : ∀ α → slice (TmType (type T)) α (F.value r) ≡ direct a α (σ α)
      initial α = trans (cong (slice (TmType (type T)) α) at-cap) (slice-section σ a α)
      applied : ∀ α t p → (R.origin (normal a) , F.fill α t) ≡ read w α (σ α) p t
      applied α t p = trans (F.boundary α t p) (sym (specializes w α (σ α) p t))
      compatible : ∀ α t p q → read w α (σ α) p t ≡ read w α (σ α) q t
      compatible α t p q = trans (sym (applied α t p)) (applied α t q)

    module Restricted (dv : Decide V) {X Y T φ} (σ : J → Y → Dim V) (δ : X → Dim Y)
        (r : Dim X) (a : Expr X T) (w : Sides X T φ) (ok : Check.Valid r a w)
        (p : Active (Cartesian.Faces.restrict δ φ) var) where
      module Rule = Sections.For.After M K dv model σ δ r (normal a) (compile w) ok p
      whole : ∀ t → Rule.Recheck.Old.value t ≡ Along.rhs σ δ w p t
      whole t = trans (Rule.whole t) (sym (Along.chosen σ δ w p t))
