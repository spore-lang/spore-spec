{-# OPTIONS --safe --without-K #-}

-- The source coordinate can be a name. A branch is checked only
-- under its guard. Compare sides before substituting that coordinate.
module Cartesian.CheckSides where

open import Foundation
open import Cartesian.Faces using (Cof; Dim; act-dim; act-assoc; _·_; Active; restrict)
open import Cartesian.Decision using (Decide; under; and?)
open import Cartesian.Uniform using (World)
open import Cartesian.FaceCases using (Stable)
open import Cartesian.SideTerms using (Symbols; module Syntax)
open import Cartesian.CheckSystem using (Cover; module Reindex; pick; module Audit)

module Checks (S : Symbols) where
  open Syntax S
  private
    variable
      A : Sort
      X Y V : Set
      φ : Cof X

  module Box {X A} (r : Dim X) (cap : Normal X A) where
    Condition : Line X A → Line X A → World X → Set
    Condition l k w = Same (at r l) cap w × Along l k w

    module P = Audit Condition
    open P public using (Compatible; Conflict; reject; module Outcome)

    check : Decide X → ∀ {φ} (c : Cover X (Line X A) φ) → Outcome.Result c
    check dx = P.Generic.decide dx stay (λ l k α →
      and? (compare dx (sub α (at r l)) (sub α cap))
           (compare (under dx) (change α l) (change α k)))
      where
        stay : ∀ l k → Stable (Condition l k)
        stay l k f (p , q) = stable (at r l) cap f p , along l k f q

    module Checked {φ} (c : Cover X (Line X A) φ) (ok : Compatible c) where
      select : ∀ (α : X → Dim V) → Active φ α → Line V A
      select α p = change α (pick c α p)

      attach : ∀ (α : X → Dim V) p → at (act-dim α r) (select α p) ≡ sub α cap
      attach α p = trans (sym (project-at α r (pick c α p))) (fst (ok α p p))

      agree : ∀ (α : X → Dim V) p q → select α p ≡ select α q
      agree α p q = snd (ok α p q)

  shift : (δ : X → Dim Y) → Cover X (Line X A) φ → Cover Y (Line Y A) (restrict δ φ)
  shift δ = Reindex.Apply.shift δ (change δ)

  module Change {X Y} (δ : X → Dim Y) where
    open Reindex δ public using (old)

    before : ∀ {φ} (c : Cover X (Line X A) φ) (α : Y → Dim V) p →
      change α (pick (shift δ c) α p) ≡ change (α · δ) (pick c (α · δ) (old φ α p))
    before {φ = φ} c α p = trans (cong (change α) (Reindex.Apply.before δ (change δ) c α p))
      (change-comp α δ (pick c (α · δ) (old φ α p)))

    module Recheck {A φ} (r : Dim X) (a : Normal X A) (c : Cover X (Line X A) φ)
                   (ok : Box.Compatible r a c) where
      module New = Box (act-dim δ r) (sub δ a) using (Compatible; module Checked)
      module Original = Box.Checked r a c ok using (attach; agree; select)
      private
        at-source : ∀ (α : Y → Dim V) p →
          sub α (at (act-dim δ r) (pick (shift δ c) α p)) ≡ sub α (sub δ a)
        at-source α p = trans (project-at α (act-dim δ r) (pick (shift δ c) α p))
          (trans (cong₂ at (act-assoc α δ r) (before c α p))
            (trans (Original.attach (α · δ) (old φ α p)) (sym (comp α δ a))))

      compatible : New.Compatible (shift δ c)
      compatible α p q = at-source α p , trans (before c α p)
        (trans (Original.agree (α · δ) (old φ α p) (old φ α q)) (sym (before c α q)))
