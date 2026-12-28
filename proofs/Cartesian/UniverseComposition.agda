{-# OPTIONS --safe --without-K #-}

-- Derive hcom in the SAME universe using Glue. The side map
-- goes from the requested type back to the cap. Check the map,
-- the transported equivalence evidence and the diagonal overlap.
module Cartesian.UniverseComposition where

open import Foundation hiding (map)
open import Cartesian.Faces using (Dim)
open import Cartesian.Filling using (Box; module Composition)
open import Cartesian.Decision using (Decide; module Test)
open import Cartesian.Pointed hiding (computes)
open import Cartesian.OpenBox using (module Row)
open import Cartesian.PointedComposition using (module Operations)
open import Cartesian.PointedEquiv using (identity; module Internal)
open import Cartesian.PointedGlue using (Univalence)
import Cartesian.PointedGlue as G
open import PathRules using (Rules; module Derived)

module For (R : Rules) {V} (eq : Decide V) {i} where
  open Derived R using (funext)
  open Test eq using (coord?)
  open Operations eq using (module Fixed; module Along; module AtSource)
  open Internal V using (module Pair)

  -- Coerce from r to a variable endpoint t. At each stage the
  -- shared function is the identity. The local function need not be.
  module Line {Z : Set i} (H : Dim V → Z → Pointed i) (r : Dim V) where
    T : Dim V → Type ⊤ i
    T t = Z , λ _ → H t
    module E t = Pair (T r) (T t) using (E; test; F; project; qualify)
    d = identity Z
    module AtMark (z : Z) = Along (λ t → H t z) using (coe; initial)
    map : ∀ t → El (E.F t)
    map t = id , λ _ z → AtMark.coe z r t

    equiv : ∀ t → El (E.E t)
    equiv t = E.qualify t (map t) (snd d)
    forward : ∀ t → E.project t (equiv t) ≡ map t
    forward t = refl

    id-map : El (E.F r)
    id-map = id , λ _ _ → id
    local-id : snd (map r) ≡ snd id-map
    local-id = funext λ _ → funext λ z → funext (AtMark.initial z r)
    at-id : map r ≡ id-map
    at-id = cong (id ,_) local-id
    diagonal-mark : snd (equiv r) tt ≡ snd (E.qualify r id-map (snd d)) tt
    diagonal-mark = cong (λ k → k , basepoint (snd (E.test r) tt id k (snd d)))
      (cong (λ g → g tt) local-id)
    diagonal : equiv r ≡ E.qualify r id-map (snd d)
    diagonal = cong (λ k → E.qualify r (id , k) (snd d)) local-id

    -- coe_equiv uses coe on the proof family, starting with
    -- the identity proof in the diagonal presentation.
    evidence : Dim V → Pointed i
    evidence t = snd (E.test t) tt id (snd (map t) tt) (snd d)
    transported : ∀ t → Along.coe evidence r t (snd (snd (equiv r) tt)) ≡ snd (snd (equiv t) tt)
    transported t = by (coord? r t)
      where
        by : Dec (r ≡ t) → Along.coe evidence r t (snd (snd (equiv r) tt)) ≡ snd (snd (equiv t) tt)
        by (yes p) = at-target t p
          where
            at-target : ∀ s → r ≡ s → Along.coe evidence r s (snd (snd (equiv r) tt)) ≡ snd (snd (equiv s) tt)
            at-target .r refl = Along.initial evidence r _
        by (no n) = Along.free evidence r t _ n

  Marks : Set i → Set (lsuc i)
  Marks Z = Z → Pointed i
  Universe : Dim V → (Z : Set i) → Pointed (lsuc i)
  Universe _ = snd (U ⊤ i) tt
  module Start = Row eq Universe using (Cell; Side; at; module AtSource)

  -- A side's cap may be attached by a nontrivial loop of types.
  -- Eliminate that attachment with a VARIABLE cap, never by UIP.
  module Source (r : Dim V) where
    Wall : Start.Cell r → Set (lsuc i)
    Wall b = Start.AtSource.Wall r (fst b) (snd b)
    module AtBase (b : Start.Cell r) = G.Row V (snd b)
      using (Normal; plain; attach; Clause; module With)
    clause : ∀ b → Wall b → Dim V → AtBase.Clause b
    clause ._ ((X , H) , refl) t =
      AtBase.attach (X , H r) (H t , snd (Line.equiv H t r) tt)

    diagonal : ∀ b (w : Wall b) → clause b w r ≡ AtBase.attach b (AtBase.plain b)
    diagonal ._ ((X , H) , refl) =
      cong (λ k → AtBase.attach (X , H r) (H r , k)) (Line.diagonal-mark H r)

    decoded : ∀ u b (w : Wall b) t →
      fst (AtBase.With.normal b u (clause b w t)) ≡ Start.AtSource.read r (fst b) (snd b) w t
    decoded u ._ ((X , H) , refl) t = cong fst
      (AtBase.With.returns (X , H r) u (H t , snd (Line.equiv H t r) tt))

    module BoxAt (u : Univalence i) (b : Start.Cell r) {P : Set}
                 (walls : Start.AtSource.System r (fst b) (snd b) P) where
      open Start.AtSource.System using (side; agree)
      module G₀ = AtBase.With b u using (module Face; pick; normal; returns)
      module K = Fixed (Universe r (fst b)) using (hcom)
      module D = Start.AtSource r (fst b) (snd b) using (read)
      open Composition using (compose; on-wall)

      -- Both branches are required even when the decision procedure
      -- chooses a witness for the side before testing the diagonal.
      Extent : Dim V → Set
      Extent t = P ⊎ (r ≡ t)
      pieces : ∀ t → Extent t → AtBase.Clause b
      pieces t (inl p) = clause b (side walls p) t
      pieces t (inr _) = AtBase.attach b (AtBase.plain b)
      agrees : ∀ t p q → pieces t p ≡ pieces t q
      agrees t (inl p) (inl q) = cong (λ w → clause b w t) (agree walls p q)
      agrees .r (inl p) (inr refl) = diagonal b (side walls p)
      agrees .r (inr refl) (inl p) = sym (diagonal b (side walls p))
      agrees t (inr _) (inr _) = refl

      glued : ∀ t → Dec (Extent t) → AtBase.Normal b
      glued t = G₀.pick (pieces t)
      type-at : ∀ t → Dec (Extent t) → Marks (fst b)
      type-at t h = fst (glued t h)

      on-face : ∀ t h p → AtBase.attach b (glued t h) ≡ pieces t p
      on-face t = G₀.Face.active (pieces t) (agrees t)
      private
        active : ∀ t h p → type-at t h ≡ D.read (side walls p) t
        active t (yes q) p = trans (cong (λ c → fst (G₀.normal c)) (agrees t q (inl p)))
          (decoded u b (side walls p) t)
        active t (no n) p = abort (n (inl p))

        initial : ∀ h → type-at r h ≡ snd b
        initial (yes p) = trans (cong (λ c → fst (G₀.normal c)) (agrees r p (inr refl)))
          (cong fst (G₀.returns (AtBase.plain b)))
        initial (no n) = abort (n (inr refl))

      input = AtSource.aligned Universe r (fst b) (snd b) walls
      -- h and k need not have made the same choice of witness.
      computes : ∀ h t k → compose (K.hcom h) input t ≡ type-at t k
      computes (yes p) t k = sym (active t k p)
      computes (no n) t k with coord? r t
      ... | yes refl = sym (initial k)
      ... | no m = vacant k
        where
          vacant : ∀ d → snd b ≡ type-at t d
          vacant (yes (inl p)) = abort (n p)
          vacant (yes (inr e)) = abort (m e)
          vacant (no _) = refl
