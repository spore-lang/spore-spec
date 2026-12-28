{-# OPTIONS --safe --without-K #-}

-- Source Extension judgments. Only formal names can occur in
-- boundary conditions. The type index, body and boundary terms
-- also have access to the ambient dimensions.
module Cartesian.BoundaryRules where

open import Foundation
open import Cartesian.Faces using (Dim; Face; const; meet; join; at; Holds; _+ᵈ_; bound; free; merge;
  Cof; surface; both; either; Active)
import Cartesian.Uniform
open import Cartesian.Decision using (Decide; and?)
open import Cartesian.BoundaryTerms using (Heads; module Terms)
open import Cartesian.SideTerms using (module Syntax)
open import Cartesian.CheckSystem using (Cover; vacant; one; union; pick; module Audit)

private
  variable
    V : Set

condition : ∀ {I Δ} → Face I → Cof (I +ᵈ Δ)
condition (const b) = surface (const b)
condition (at i b) = surface (at (bound i) b)
condition (meet p q) = both (condition p) (condition q)
condition (join p q) = either (condition p) (condition q)

active : ∀ {I Δ} (φ : Face I) (ρ : Δ → Dim V) (σ : I → Dim V) →
  Holds φ σ → Active (condition φ) (merge σ ρ)
active (const true) ρ σ p = p
active (const false) ρ σ ()
active (at _ _) ρ σ p = p
active (meet p q) ρ σ (u , v) = active p ρ σ u , active q ρ σ v
active (join p q) ρ σ (inl u) = inl (active p ρ σ u)
active (join p q) ρ σ (inr v) = inr (active q ρ σ v)

module Source {K T} (H : Heads K T) (I Δ : Set) where
  open Syntax K hiding (at)
  open Terms H
  Xs = I +ᵈ Δ
  Term = Expr Xs
  TypeIndex = Normal Xs T
  private
    variable
      φ ψ : Face I

  data Rows : Face I → Set where
    empty : Rows (const false)
    entry : Term → Rows φ
    more : Rows φ → Rows ψ → Rows (join φ ψ)

  system : Rows φ → Cover Xs Term (condition φ)
  system empty = vacant
  system (entry t) = one t
  system (more a b) = union (system a) (system b)

  side : Rows φ → (σ : I → Dim V) → Holds φ σ → Term
  side empty _ ()
  side (entry t) σ p = t
  side (more a b) σ (inl p) = side a σ p
  side (more a b) σ (inr q) = side b σ q

  chosen : (w : Rows φ) (ρ : Δ → Dim V) → ∀ σ p →
    side w σ p ≡ pick (system w) (merge σ ρ) (active φ ρ σ p)
  chosen empty _ _ ()
  chosen (entry _) _ _ _ = refl
  chosen (more a b) ρ σ (inl p) = chosen a ρ σ p
  chosen (more a b) ρ σ (inr q) = chosen b ρ σ q

  -- Conversely every generic check on the combined context comes
  -- from some actual formal and ambient assignments.
  private
    split : (w : Rows φ) (α : Xs → Dim V) (p : Active (condition φ) α) →
      Σ (Holds φ (α ∘ bound)) λ h → pick (system w) α p ≡ side w (α ∘ bound) h
    split empty _ ()
    split (entry {φ} b) α p = back φ p , refl
      where
        back : ∀ χ → Active (condition χ) α → Holds χ (α ∘ bound)
        back (const true) q = tt
        back (const false) ()
        back (at _ _) q = q
        back (meet χ ω) (u , v) = back χ u , back ω v
        back (join χ ω) (inl u) = inl (back χ u)
        back (join χ ω) (inr v) = inr (back ω v)
    split (more b c) α (inl p) = inl (fst s) , snd s
      where s = split b α p
    split (more b c) α (inr p) = inr (fst s) , snd s
      where s = split c α p

    align : ∀ (α : Xs → Dim V) {b c} → b ≡ c →
      replace α b ≡ replace (merge (α ∘ bound) (α ∘ free)) c
    align α {f , t} refl = cong (f ,_) (resp (λ { (bound _) → refl ; (free _) → refl }) t)

  -- Each active row of c has a matching row of d, possibly
  -- obtained by splitting its guard and specializing the body.
  Refines : Rows φ → Rows ψ → Set₁
  Refines {φ} {ψ} c d = ∀ {V} (ρ : Δ → Dim V) (σ : I → Dim V) (p : Holds φ σ) →
    Σ (Holds ψ σ) λ q →
      replace (merge σ ρ) (side c σ p) ≡ replace (merge σ ρ) (side d σ q)

  identity : (w : Rows φ) → Refines w w
  identity w ρ σ p = p , refl

  combine : ∀ {χ ω} {c : Rows φ} {d : Rows ψ} {e : Rows χ} {f : Rows ω} →
    Refines c e → Refines d f → Refines (more c d) (more e f)
  combine a b ρ σ (inl p) with a ρ σ p
  ... | q , r = inl q , r
  combine a b ρ σ (inr p) with b ρ σ p
  ... | q , r = inr q , r

  module AtType (a : TypeIndex) where
    module Test = Audit (Matches a)
    Well : Rows φ → Set₁
    Well w = Test.Compatible (system w)

    joint : {c : Rows φ} {d : Rows ψ} → Well c → Well d →
      (∀ {V} (ρ : Δ → Dim V) σ p q → replace (merge σ ρ) (side c σ p) ≡
        replace (merge σ ρ) (side d σ q)) → Well (more c d)
    joint u v e α (inl p) (inl q) = u α p q
    joint u v e α (inr p) (inr q) = v α p q
    joint {c = c} {d} u v e α (inl p) (inr q) = fst (u α p p) ,
      trans (align α (snd s)) (trans (e (α ∘ free) (α ∘ bound) (fst s) (fst t)) (sym (align α (snd t))))
      where s = split c α p
            t = split d α q
    joint {c = c} {d} u v e α (inr q) (inl p) = fst (v α q q) ,
      trans (align α (snd t)) (trans (sym (e (α ∘ free) (α ∘ bound) (fst s) (fst t))) (sym (align α (snd s))))
      where s = split c α p
            t = split d α q

    -- Adding a total branch checks the body and all declared
    -- walls, including pairs belonging to different clauses.
    Introduces : Rows φ → Term → Set₁
    Introduces w b = Well (more (entry {φ = const true} b) w)

    module Checker (dx : Decide Xs) where
      module Finite = Test.Generic dx (stay a) (λ b c σ →
        and? (compare dx (sub σ (tag b)) (sub σ a)) (equal dx (replace σ b) (replace σ c)))
      check : (w : Rows φ) → Test.Outcome.Result (system w)
      check w = Finite.decide (system w)

      module Result (w : Rows φ) where
        open Test.Outcome (system w) using (Pass; accept; failure)
        Passes = Pass (check w)
        sound : Passes → Well w
        sound = accept (check w)
        conflict : ¬ Passes → Test.Conflict (system w) (system w)
        conflict = failure (check w)
        rejects : ¬ Passes → ¬ Well w
        rejects n = Test.reject (system w) (conflict n)

    module Checked {φ} (w : Rows φ) (ok : Well w) where
      private
        chosen-at : ∀ (ρ : Δ → Dim V) σ p q →
          Matches a (side w σ p) (side w σ q) (Cartesian.Uniform.world V (merge σ ρ))
        chosen-at ρ σ p q = subst (λ t → Matches a t (side w σ q) _) (sym (chosen w ρ σ p))
          (subst (λ t → Matches a _ t _) (sym (chosen w ρ σ q))
            (ok (merge σ ρ) (active φ ρ σ p) (active φ ρ σ q)))

      typed : ∀ (ρ : Δ → Dim V) σ p →
        tag (replace (merge σ ρ) (side w σ p)) ≡ sub (merge σ ρ) a
      typed ρ σ p = trans (type-of (merge σ ρ) (side w σ p)) (fst (chosen-at ρ σ p p))

      common : ∀ (ρ : Δ → Dim V) σ p q →
        replace (merge σ ρ) (side w σ p) ≡ replace (merge σ ρ) (side w σ q)
      common ρ σ p q = snd (chosen-at ρ σ p q)

      -- Every pair in d maps to a pair already checked in w. The
      -- converse direction requires a separate refinement.
      inherit : ∀ {ψ} {d : Rows ψ} → Refines d w → Well d
      inherit {ψ} {d} link α p q =
        trans (sym (type-of α (pick (system d) α p)))
          (trans (cong tag (snd u))
            (trans (typed ρ σ (fst u)) (resp (λ { (bound _) → refl ; (free _) → refl }) a))) ,
        trans (snd u) (trans (common ρ σ (fst u) (fst v)) (sym (snd v)))
        where
          ρ = α ∘ free
          σ = α ∘ bound
          find : ∀ h → Σ (Holds φ σ) λ k →
            replace α (pick (system d) α h) ≡ replace (merge σ ρ) (side w σ k)
          find h with split d α h
          ... | j , e with link ρ σ j
          ...   | k , e′ = k , trans (align α e) e′
          u = find p
          v = find q
