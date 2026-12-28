{-# OPTIONS --safe --without-K --two-level #-}

-- Check the same source at each generic clause. Derivations keep
-- their inferred argument. Failures keep the offending clause.
open import Foundation
open import Cartesian.Decision using (Decide; module Verdict)
open import Cartesian.ImplicitLists using (Binding; Rhs; list; other; module For)

module Cartesian.ListClauses {Name A P : Set} (lookup : Name → Binding)
    (da : Decide A) (dp : Decide P) (endpoint : P → Bool → A ⊎ A) where

open import Cartesian.Faces using (Face; Holds; Dim; var; bound; _+ᵈ_; _·_; act; act-assoc; restrict-out; merge)
import Cartesian.Cover as DNF
import Cartesian.BoundaryRules as Rules
open import Cartesian.BoundaryTerms using (module Terms)
import Cartesian.Clauses as Clauses
open For lookup da dp endpoint

private
  variable
    V W I Δ : Set

-- A literal, an implicit call and an explicit call may overlap.
-- Each active row records exactly the element code of its fibre.
module Output {I Δ} (n : Expected (I +ᵈ Δ)) where
  module R = Rules.Source heads I Δ
  module E = Terms heads
  open R.AtType n using (Well; from-sides)
  row : A → R.Term
  row a = inr a , atom (other a)

  record Canonical {φ} (w : R.Rows φ) : Set₁ where
    field
      at-row : ∀ {V} (α : R.Xs → Dim V) h → Σ A λ a →
        (R.side w (α ∘ bound) h ≡ row a) × (atom (list a) ≡ sub α n)
  open Canonical public

  combine : ∀ {φ ψ} {w : R.Rows φ} {v : R.Rows ψ} →
    Canonical w → Canonical v → Canonical (R.more w v)
  at-row (combine f g) α (inl h) = at-row f α h
  at-row (combine f g) α (inr h) = at-row g α h

  well : ∀ {φ} {w : R.Rows φ} → Canonical w → Well w
  well {w = w} f = from-sides w λ α p q →
    let _ , x , u = at-row f α p
        _ , y , v = at-row f α q
    in trans (cong (sub α ∘ E.tag) x) u ,
       cong (E.replace α) (trans x (trans (cong row (inject (trans u (sym v)))) (sym y)))

module Check {I Δ} (di : Decide I) (n : Expected (I +ᵈ Δ)) (e : Rhs Name A) where
  open DNF I di using (Clause; Cover; post)
  open Clauses di using (clauses; live; recover; formula; parse; expand; module Specialize)
  open Specialize Δ using (fixes) renaming (restrict to assign)
  Xs = I +ᵈ Δ

  AtClause : Clause → Set
  AtClause c = Checks e (sub (assign c) n)

  Each : Cover → Set
  Each [] = ⊤
  Each (c ∷ cs) = AtClause c × Each cs

  coherent-rows : ∀ cs (ds es : Each cs) → ds ≡ es
  coherent-rows [] _ _ = refl
  coherent-rows (c ∷ cs) (d , ds) (f , fs) = cong₂ _,_ (coherent e d f) (coherent-rows cs ds fs)

  Bad : Cover → Set
  Bad cs = Σ Clause λ c → At c cs × (¬ AtClause c)

  private
    check-all : (cs : Cover) → Each cs ⊎ Bad cs
    check-all [] = inl tt
    check-all (c ∷ cs) with check e (sub (assign c) n)
    ... | no fail = inr (c , here , fail)
    ... | yes d with check-all cs
    ...   | inl rest = inl (d , rest)
    ...   | inr (k , i , fail) = inr (k , there i , fail)

    get : ∀ {c cs} → Each cs → At c cs → AtClause c
    get ds here = fst ds
    get ds (there i) = get (snd ds) i

  -- A false guard has a scope check of its own, but emits no row.
  Accepted : Cover → Set
  Accepted cs = Each cs × (cs ≡ [] → Scoped e n)
  Failure : Cover → Set
  Failure cs = Bad cs ⊎ ((cs ≡ []) × (¬ Scoped e n))

  decide : (cs : Cover) → Accepted cs ⊎ Failure cs
  decide [] with synth e n
  ... | yes h = inl (tt , λ _ → h)
  ... | no fail = inr (inr (refl , fail))
  decide cs@(_ ∷ _) with check-all cs
  ... | inl ds = inl (ds , λ ())
  ... | inr fail = inr (inl fail)

  rejects : ∀ {cs} → Failure cs → ¬ Accepted cs
  rejects (inl (_ , k , fail)) (ds , _) = fail (get ds k)
  rejects (inr (p , fail)) (_ , dead) = fail (dead p)

  module Run (φ : Face I) where
    cs = clauses φ
    open Verdict (Accepted cs) (Failure cs) (rejects {cs}) public
    result : Result
    result = decide cs

  -- At any later assignment every selected row still types the
  -- *original* RHS. It need not be the first row to become active.
  choose : ∀ cs → Each cs → (α : Xs → Dim V) → Holds (formula cs) (α ∘ bound) →
    Checks e (sub α n)
  choose [] ds α ()
  choose (c ∷ cs) (d , _) α (inl u) = convert e
    (trans (comp α (assign c) n) (resp (fixes c α (parse c u)) n)) (restrict e α d)
  choose (c ∷ cs) (_ , ds) α (inr v) = choose cs ds α v

  Every : Face I → Set₁
  Every φ = ∀ {V} (α : Xs → Dim V) → Holds φ (α ∘ bound) → Checks e (sub α n)

  sound : ∀ φ → Each (clauses φ) → Every φ
  sound φ ds α h = choose (clauses φ) ds α (expand φ h)

  -- Completeness tests an open point, not the two vertices of
  -- every free coordinate. No finiteness assumption on names.
  complete : ∀ φ → Every φ → Each (clauses φ)
  complete φ everywhere = collect (clauses φ) id
    where
      collect : ∀ cs → (∀ {c} → At c cs → At c (clauses φ)) → Each cs
      collect [] inc = tt
      collect (c ∷ cs) inc = everywhere (assign c)
        (post φ (var ∘ bound) (recover φ (c , inc here , live φ (inc here)))) ,
        collect cs (λ i → inc (there i))

  open Output n public using (module R; row; Canonical; at-row; well)

  emit : ∀ cs → Each cs → R.Rows (formula cs)
  emit [] _ = R.empty
  emit (c ∷ cs) (d , ds) = R.more (R.entry (row (fst d))) (emit cs ds)

  selected : ∀ cs ds (α : Xs → Dim V) h →
    R.side (emit cs ds) (α ∘ bound) h ≡ row (fst (choose cs ds α h))
  selected [] ds α ()
  selected (c ∷ cs) (d , ds) α (inl h) = refl
  selected (c ∷ cs) (d , ds) α (inr h) = selected cs ds α h

  canonical : ∀ cs ds → Canonical (emit cs ds)
  at-row (canonical cs ds) α h = _ , selected cs ds α h , snd (snd (choose cs ds α h))

  module Given (φ : Face I) (ds : Each (clauses φ)) where
    derive : Every φ
    derive = sound φ ds

    -- Compare arbitrary, independently chosen proofs of the guard.
    -- A later substitution may change which clause is selected.
    stable : ∀ (α : Xs → Dim V) (β : V → Dim W) h k →
      convert e (comp β α n) (restrict e β (derive α h)) ≡ derive (β · α) k
    stable α β h k = coherent e _ _

    consistent : ∀ (α : Xs → Dim V) (β : V → Dim W) h k →
      fst (derive α h) ≡ fst (derive (β · α) k)
    consistent α β h k = cong fst (stable α β h k)

    rerun : ∀ (α : Xs → Dim V) (β : V → Dim W) h →
      check e (sub (β · α) n) ≡ yes (convert e (comp β α n) (restrict e β (derive α h)))
    rerun α β h = computes e _ _

-- Restrict formal dimensions by endpoints, identification or renaming.
-- Ambient inputs may use any of the newly available coordinates.
module Change {I Δ J Γ} (di : Decide I) (dj : Decide J)
    (n : Expected (I +ᵈ Δ)) (e : Rhs Name A) (φ : Face I)
    (δ : I → Dim J) (ρ : Δ → Dim (J +ᵈ Γ)) where
  θ = merge ((var ∘ bound) · δ) ρ
  ψ = act δ φ
  module Before = Check di n e
  module After = Check dj (sub θ n) e
  module Old = Clauses di
  module New = Clauses dj

  original : ∀ (α : J +ᵈ Γ → Dim V) → Holds ψ (α ∘ bound) →
    Holds φ ((α · θ) ∘ bound)
  original α h = DNF.pointwise I di φ (λ x → sym (act-assoc α (var ∘ bound) (δ x)))
    (restrict-out φ δ (α ∘ bound) h)

  module From (ds : Before.Each (Old.clauses φ)) where
    before = Before.sound φ ds

    -- Regenerate every live derivation from the original source.
    -- Neither an ordering of the covers nor an inverse of δ is needed.
    after : After.Every ψ
    after α h = convert e (sym (comp α θ n)) (before (α · θ) (original α h))

    rows : After.Each (New.clauses ψ)
    rows = After.complete ψ after

    -- Independently running the finite checker can neither reject a
    -- live clause nor choose a different argument on an intersection.
    agrees : (fresh : After.Each (New.clauses ψ)) →
      ∀ (α : J +ᵈ Γ → Dim V) h k →
      convert e (comp α θ n) (After.sound ψ fresh α h) ≡ before (α · θ) k
    agrees fresh α h k = coherent e _ _

    -- The sole remaining condition for a fresh run is synthesis
    -- in the ambient context if the new cover becomes empty.
    module Fresh = After.Run ψ
    Rest = New.clauses ψ ≡ [] → Scoped e (sub θ n)
    sufficient : Rest → Fresh.Pass Fresh.result
    sufficient dead = Fresh.passes Fresh.result (rows , dead)
    necessary : Fresh.Pass Fresh.result → Rest
    necessary ok = snd (Fresh.accept Fresh.result ok)

    rechecked : (ok : Fresh.Pass Fresh.result) → fst (Fresh.accept Fresh.result ok) ≡ rows
    rechecked ok = After.coherent-rows Fresh.cs _ _
