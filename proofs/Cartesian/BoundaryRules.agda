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

active : ∀ {I Δ} (φ : Face I) (α : I +ᵈ Δ → Dim V) →
  Holds φ (α ∘ bound) → Active (condition φ) α
active (const true) α p = p
active (const false) α ()
active (at _ _) α p = p
active (meet p q) α (u , v) = active p α u , active q α v
active (join p q) α (inl u) = inl (active p α u)
active (join p q) α (inr v) = inr (active q α v)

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

  chosen : (w : Rows φ) (α : Xs → Dim V) → ∀ p →
    side w (α ∘ bound) p ≡ pick (system w) α (active φ α p)
  chosen empty _ ()
  chosen (entry _) _ _ = refl
  chosen (more a b) α (inl p) = chosen a α p
  chosen (more a b) α (inr q) = chosen b α q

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

    -- A syntax-directed checker can establish the judgment on rows
    -- directly, without rebuilding the generic search on the cover.
    from-sides : (w : Rows φ) →
      (∀ {V} (α : Xs → Dim V) p q → Matches a
        (side w (α ∘ bound) p) (side w (α ∘ bound) q) (Cartesian.Uniform.world V α)) → Well w
    from-sides w ok α p q =
      let j , u = split w α p
          k , v = split w α q
          match = λ b c → Matches a b c (Cartesian.Uniform.world _ α)
      in cast (sym (cong₂ match u v)) (ok α j k)

    joint : {c : Rows φ} {d : Rows ψ} → Well c → Well d →
      (∀ {V} (ρ : Δ → Dim V) σ p q → replace (merge σ ρ) (side c σ p) ≡
        replace (merge σ ρ) (side d σ q)) → Well (more c d)
    joint {c = c} {d} u v e α =
      let cross : ∀ p q → replace α (pick (system c) α p) ≡ replace α (pick (system d) α q)
          cross p q =
            let s = split c α p
                t = split d α q
                middle = e (α ∘ free) (α ∘ bound) (fst s) (fst t)
            in trans (align α (snd s)) (trans middle (sym (align α (snd t))))
      in λ where
        (inl p) (inl q) → u α p q
        (inr p) (inr q) → v α p q
        (inl p) (inr q) → fst (u α p p) , cross p q
        (inr q) (inl p) → fst (v α q q) , sym (cross p q)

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
        private module O = Test.Outcome (system w)
        Passes = O.Pass (check w)
        sound = O.accept (check w)
        conflict = O.failure (check w)
        rejects = O.rejects (check w)

    module Checked {φ} (w : Rows φ) (ok : Well w) where
      private
        chosen-at : ∀ (ρ : Δ → Dim V) σ p q →
          Matches a (side w σ p) (side w σ q) (Cartesian.Uniform.world V (merge σ ρ))
        chosen-at ρ σ p q = subst (λ t → Matches a t (side w σ q) _) (sym (chosen w (merge σ ρ) p))
          (subst (λ t → Matches a _ t _) (sym (chosen w (merge σ ρ) q))
            (ok (merge σ ρ) (active φ (merge σ ρ) p) (active φ (merge σ ρ) q)))

      typed : ∀ (ρ : Δ → Dim V) σ p →
        tag (replace (merge σ ρ) (side w σ p)) ≡ sub (merge σ ρ) a
      typed ρ σ p = trans (type-of (merge σ ρ) (side w σ p)) (fst (chosen-at ρ σ p p))

      common : ∀ (ρ : Δ → Dim V) σ p q →
        replace (merge σ ρ) (side w σ p) ≡ replace (merge σ ρ) (side w σ q)
      common ρ σ p q = snd (chosen-at ρ σ p q)

    -- A refinement selects a row at the very same substitution.
    -- Agreement pulls back and a counterexample travels forward.
    module Along {φ ψ} (c : Rows φ) (d : Rows ψ) (link : Refines c d) where
      private
        module Probe {V} (α : Xs → Dim V) where
          find : ∀ p → Σ (Active (condition ψ) α) λ q →
            replace α (pick (system c) α p) ≡ replace α (pick (system d) α q)
          find p with split c α p
          ... | j , e with link (α ∘ free) (α ∘ bound) j
          ...   | k , r = active ψ α k , trans (align α e)
            (trans r (sym (align α (sym (chosen d α k)))))

          from into : Active (condition φ) α → Term
          from = pick (system c) α
          into p = pick (system d) α (fst (find p))
          pull : ∀ p q → Matches a (into p) (into q) (Cartesian.Uniform.world V α) →
            Matches a (from p) (from q) (Cartesian.Uniform.world V α)
          pull p q (t , e) =
            trans (sym (type-of α (from p)))
              (trans (cong tag (snd (find p))) (trans (type-of α (into p)) t)) ,
            trans (snd (find p)) (trans e (sym (snd (find q))))

      inherit : Well d → Well c
      inherit ok α p q = Probe.pull α p q (ok α (fst (Probe.find α p)) (fst (Probe.find α q)))

      report : Test.Conflict (system c) (system c) → Test.Conflict (system d) (system d)
      report (α , p , q , n) = α , fst (Probe.find α p) , fst (Probe.find α q) , n ∘ Probe.pull α p q

    -- What a checked abstraction supplies at one choice of probe
    -- names. These proofs refer only to the residual syntax.
    BodyChecks : Set → Rows φ → Term → Set
    BodyChecks V w b =
      (∀ (ρ : Δ → Dim V) σ → tag (replace (merge σ ρ) b) ≡ sub (merge σ ρ) a) ×
      (∀ (ρ : Δ → Dim V) σ h → replace (merge σ ρ) b ≡ replace (merge σ ρ) (side w σ h))

    checked-body : ∀ {V} (w : Rows φ) b → Introduces w b → BodyChecks V w b
    checked-body w b good = (λ ρ σ → All.typed ρ σ (inl tt)) ,
      (λ ρ σ h → All.common ρ σ (inl tt) (inr h))
      where module All = Checked (more (entry {φ = const true} b) w) good

    inherit-body : {c : Rows φ} {d : Rows ψ} → Refines d c → ∀ b → Introduces c b → Introduces d b
    inherit-body {c = c} {d} link b ok = Along.inherit (more body d) (more body c)
      (combine (identity body) link) ok
      where body = entry {φ = const true} b
