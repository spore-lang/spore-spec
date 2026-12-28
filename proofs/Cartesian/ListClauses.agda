{-# OPTIONS --safe --without-K --two-level #-}

-- Check the same source at each generic clause. Derivations keep
-- their inferred argument. Failures keep the offending clause.
open import Foundation
open import Cartesian.Decision using (Decide)
open import Cartesian.ImplicitLists using (Binding; Rhs; list; other; module For)

module Cartesian.ListClauses {Name A P : Set} (lookup : Name → Binding)
    (da : Decide A) (dp : Decide P) (endpoint : P → Bool → A ⊎ A) where

open import Cartesian.Faces using (Dim; bound; _+ᵈ_)
import Cartesian.BoundaryRules as Rules
open import Cartesian.BoundaryTerms using (module Terms)
import Cartesian.Clauses as Clauses
open For lookup da dp endpoint

private
  variable
    V : Set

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

module Change {I Δ J Γ} (di : Decide I) (dj : Decide J)
    (n : Expected (I +ᵈ Δ)) (e : Rhs Name A) = Run.Change e {I} {Δ} {J} {Γ} di dj n

module Check {I Δ} (di : Decide I) (n : Expected (I +ᵈ Δ)) (e : Rhs Name A) where
  open Run.Check e di n public
  open Clauses di using (formula)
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
