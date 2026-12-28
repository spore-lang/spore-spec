{-# OPTIONS --safe --without-K #-}

-- Each label names a local fibre with its own term declarations.
-- The index of the ambient type must compute to that fibre under
-- the guard. Distinct labels may be used on disjoint faces.
module Cartesian.FibreRules where

open import Foundation
open import Cartesian.Faces using (Dim; Cof; Active; act-dim; act-assoc; restrict; _·_)
open import Cartesian.Decision using (Decide; and?; under)
open import Cartesian.Uniform using (World; world)
open import Cartesian.FaceCases using (Stable)
open import Cartesian.CheckSystem using (Cover; module Reindex; pick; module Audit)
open import Cartesian.SideTerms using (Symbols; module Syntax)

module Over {K T C U L} (index : L → Symbols.Vertex K T) (root : Symbols.Vertex C U) where
  module A = Syntax K
  open Syntax C
  private
    variable
      X Y V : Set

  Row : Set → Set
  Row X = L × Line X U

  move : (δ : X → Dim Y) → Row X → Row Y
  move δ (k , a) = k , change δ a

  module Box {X} (x : A.Normal X T) (r : Dim X) where
    Condition : Row X → Row X → World X → Set
    Condition (k , a) (l , b) w = A.Same x (A.atom (index k)) w ×
      Same (at r a) (atom root) w × ((k ≡ l) × Along a b w)

    module Check = Audit Condition
    open Check public using (Compatible; reject; module Outcome)

    decide : Decide L → Decide X → ∀ {φ} (c : Cover X (Row X) φ) → Outcome.Result c
    decide dl dx = Check.Generic.decide dx stay test
      where
        stay : ∀ a b → Stable (Condition a b)
        stay (k , a) (l , b) f (p , q , e , h) =
          A.stable x (A.atom (index k)) f p , stable (at r a) (atom root) f q , e , along a b f h
        test : ∀ a b (α : X → Dim X) → Dec (Condition a b (world X α))
        test (k , a) (l , b) α = and? (A.compare dx (A.sub α x) (A.atom (index k)))
          (and? (compare dx (sub α (at r a)) (atom root))
            (and? (dl k l) (compare (under dx) (change α a) (change α b))))

    module Checked {φ} (c : Cover X (Row X) φ) (ok : Compatible c) where
      select : (α : X → Dim V) → Active φ α → Row V
      select α p = move α (pick c α p)
      match : ∀ (α : X → Dim V) p → A.sub α x ≡ A.atom (index (fst (select α p)))
      match α p = fst (ok α p p)
      attach : ∀ (α : X → Dim V) p → at (act-dim α r) (snd (select α p)) ≡ atom root
      attach α p = trans (sym (project-at α r (snd (pick c α p)))) (fst (snd (ok α p p)))
      agree : ∀ (α : X → Dim V) p q → select α p ≡ select α q
      agree α p q = cong₂ _,_ (fst (snd (snd (ok α p q)))) (snd (snd (snd (ok α p q))))

  module Change {X Y} (δ : X → Dim Y) where
    open Reindex δ public using (old)
    open Reindex.Apply δ (move δ) public using (shift)

    before : ∀ {φ} (c : Cover X (Row X) φ) (α : Y → Dim V) p →
      move α (pick (shift c) α p) ≡ move (α · δ) (pick c (α · δ) (old φ α p))
    before {φ = φ} c α p = trans (cong (move α) (Reindex.Apply.before δ (move δ) c α p))
      (cong (fst b ,_) (change-comp α δ (snd b)))
      where b = pick c (α · δ) (old φ α p)

    module Recheck {φ} (x : A.Normal X T) (r : Dim X) (c : Cover X (Row X) φ)
                   (ok : Box.Compatible x r c) where
      module Was = Box.Checked x r c ok using (match; attach; agree)
      compatible : Box.Compatible (A.sub δ x) (act-dim δ r) (shift c)
      compatible α p q = trans (A.comp α δ x) (trans (Was.match ρ (back p))
          (sym (cong (λ u → A.atom (index (fst u))) e))) ,
        trans (project-at α (act-dim δ r) (snd (pick (shift c) α p)))
          (trans (cong₂ at (act-assoc α δ r) (cong snd e)) (Was.attach ρ (back p))) ,
        cong fst h , cong snd h
        where
          ρ = α · δ
          back = old φ α
          e = before c α p
          h = trans e (trans (Was.agree ρ (back p) (back q)) (sym (before c α q)))
