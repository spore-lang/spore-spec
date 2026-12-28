{-# OPTIONS --safe --without-K --two-level #-}

-- Changing the presentation of the same boundary. A face can be
-- split, repeated, specialized or reordered. Reuse the old input
-- on neutrals and transport its contacts to the selected new rows.
module Cartesian.RefineExtension where

open import Foundation
open import Cartesian.Faces using (Dim; const; merge)
open import Cartesian.Decision using (Decide; holds?)
open import Cartesian.BoundaryTerms using (Heads; module Terms)
open import Cartesian.BoundaryRules using (module Source)
open import Cartesian.SideTerms using (module Syntax)
import Cartesian.BoundaryModel as Model
import Cartesian.CanonicalExtension as Canonical
import Cartesian.Extension as E
import Cartesian.Projection as Projection
open import PathRules using (Rules; module Derived)

module From {K T} (H : Heads K T) {I Δ} (a : Source.TypeIndex H I Δ) {φ ψ}
    (old : Source.Rows H I Δ φ) (new : Source.Rows H I Δ ψ)
    (forward : Source.Refines H I Δ old new)
    (backward : Source.Refines H I Δ new old) where
  open Source H I Δ
  open AtType a using (Well; Introduces; module Checked)
  open Terms H using (Expr; tag; replace)

  preserve : Well old → Well new
  preserve ok = Checked.inherit old ok {d = new} backward
  reflect : Well new → Well old
  reflect ok = Checked.inherit new ok {d = old} forward

  introduce : ∀ t → Introduces old t → Introduces new t
  introduce t ok = Checked.inherit (more body old) ok {d = more body new}
    (combine (identity body) backward)
    where body = entry {φ = const true} t

  invert : ∀ t → Introduces new t → Introduces old t
  invert t ok = Checked.inherit (more body new) ok {d = more body old}
    (combine (identity body) forward)
    where body = entry {φ = const true} t

  module CheckedBoth (src : Well old) (dst : Well new) where
    module Old = Checked old src using (typed; common)
    module New = Checked new dst using (typed)

    module TermsAt (L : Set) where
      module P = Projection.Over H a old src L
      module Q = Projection.Over H a new dst L

      compile : P.Cube → Q.Cube
      compile (P.variable₀ x) = Q.variable₀ x
      compile (P.lam t h) = Q.lam t (introduce t h)
      compile (P.alias p) = Q.alias (compile p)
      compile (P.eta p) = Q.eta (compile p)

      private
        head : ∀ {V} p (ρ : Δ → Dim V) σ → P.head p ρ σ ≡ Q.head (compile p) ρ σ
        head (P.variable₀ x) ρ σ = refl
        head (P.lam t h) ρ σ = refl
        head (P.alias p) ρ σ = head p ρ σ
        head (P.eta p) ρ σ = head p ρ σ

      reduces : ∀ {V} p (ρ : Δ → Dim V) σ → P.whnf p ρ σ ≡ Q.whnf (compile p) ρ σ
      reduces p ρ σ with holds? φ σ | holds? ψ σ
      ... | no _ | no _ = head p ρ σ
      ... | yes h | no m = abort (m (fst (forward ρ σ h)))
      ... | no m | yes k = abort (m (fst (backward ρ σ k)))
      ... | yes h | yes k = cong inr (trans (Old.common ρ σ h (fst b)) (sym (snd b)))
        where b = backward ρ σ k

    module Interpret (M : Rules) {V i} (dv : Decide V)
        (B : Syntax.Normal K V T → Set i) (read : (e : Expr V) → B (tag e)) where
      open Derived M using (funext)
      open Model.Over H dv B read using (same; same-trans; module Block)
      module U = Block a old src using (walls)
      module W = Block a new dst using (walls)

      -- The new boundary asks for a contact on each new row. The
      -- incoming contact ends at the selected old expression.
      adapt : E.Ext U.walls → E.Ext W.walls
      E.apply (adapt x) = E.apply x
      E.boundary (adapt x) _ ρ σ h = trans (E.boundary x tt ρ σ (fst b))
        (same (sym (snd b)) (Old.typed ρ σ (fst b)) (New.typed ρ σ h))
        where b = backward ρ σ h

      module Apply {L} (lookup : L → E.Ext U.walls) where
        open TermsAt L using (module P; module Q; compile; reduces)
        module A = Canonical.For M H dv B read a old src lookup
        module D = Canonical.For M H dv B read a new dst (adapt ∘ lookup)
        private
          checks : ∀ b → A.Checks b → D.Checks b
          checks b (t , c) = t , λ ρ σ h →
            trans (c ρ σ (fst (backward ρ σ h))) (sym (snd (backward ρ σ h)))

          rebuild : ∀ b c → adapt (A.rebuild b c) ≡ D.rebuild b (checks b c)
          rebuild b (t , c) = cong (E.intro {w = W.walls} _)
            (funext λ _ → funext λ ρ → funext λ σ → funext λ h →
              let k = backward ρ σ h in
              same-trans (c ρ σ (fst k)) (sym (snd k)) (t ρ σ)
                (Old.typed ρ σ (fst k)) (New.typed ρ σ h))

          -- Equality at the generic point selects the same neutral
          -- or the same computed expression on both sides.
          agree : ∀ p f e d → adapt (A.interpret p f e) ≡ D.interpret (compile p) f d
          agree p (inl _) e d = refl
          agree p (inr b) e d = trans (rebuild b c)
            (cong (D.rebuild b) (D.checks-unique b (checks b c) (D.checks (compile p) b d)))
            where c = A.checks p b e

        -- An equation of the entire records, including contacts.
        -- No uniqueness for arbitrary inhabitants of Ext is used.
        whole : ∀ p → adapt (A.canonical p) ≡ D.canonical (compile p)
        whole p = trans (cong adapt (A.agree p (Q.fresh (compile p)) e))
          (agree p (Q.fresh (compile p)) e refl)
          where e = reduces p P.ambient P.formal
