{-# OPTIONS --safe --without-K #-}

-- The two eliminators have the same action on the shared
-- comparison. Check them on their actual, different local actions.
module Cartesian.PairedEquality where

open import Foundation
open import Cartesian.Paired
open import Cartesian.Relations using (over)
open import Cartesian.PointedEquality using (module Based; module Lines)

private
  variable
    J : Set
    i j : Level

join : (A : Pair J i) (D : FamilyAt A j) (x : Value A) → Value (fibre A D x) → Value (extend A D)
join A D x y = together ((fst (first x) , fst (first y)) , (λ α → snd (first x) α , snd (first y) α))
  ((fst (second x) , fst (second y)) , (λ α → snd (second x) α , snd (second y) α)) (holds x , holds y)

module From (V : Set) {J i} (A : Pair J i) (x : Value A) where
  module X = Based (left A) (first x) using (identity; same; module Induction; module Lines)
  module Y = Based (right A) (second x) using (identity; same; module Induction; module Lines)
  module P = X.Lines V using (paths; constant; module Weak; module Bridge)
  module Q = Y.Lines V using (paths; constant; module Weak; module Bridge)

  identity : FamilyAt A i
  identity = family X.identity Y.identity (λ u v → over (relates A) (holds x))
  paths : FamilyAt A i
  paths = family P.paths Q.paths (λ u v → over (relates A) (holds x))
  Id = fibre A identity
  Path = fibre A paths

  same : Value (Id x)
  same = together X.same Y.same refl
  constant-path : Value (Path x)
  constant-path = together P.constant Q.constant refl

  module Strict {j} (C : FamilyAt (extend A identity) j)
      (d : Value (fibre (extend A identity) C (join A identity x same))) where
    result : ∀ y → Value (Id y) → Pair J j
    result y p = fibre (extend A identity) C (join A identity y p)
    module F = X.Induction (L C) (first d) using (induct)
    module G = Y.Induction (R C) (second d) using (induct)
    induct : ∀ y p → Value (result y p)
    first (induct y p) = F.induct (first y) (first p)
    second (induct y p) = G.induct (second y) (second p)
    holds (induct (together (_ , _) (_ , _) _) (together (refl , _) (refl , _) refl)) = holds d
    beta : induct x same ≡ d
    beta = refl

  module Weak {j} (C : FamilyAt (extend A paths) j)
      (d : Value (fibre (extend A paths) C (join A paths x constant-path))) where
    result : ∀ y → Value (Path y) → Pair J j
    result y p = fibre (extend A paths) C (join A paths y p)
    module F = P.Weak (L C) (first d) using (induct)
    module G = Q.Weak (R C) (second d) using (induct)
    induct : ∀ y p → Value (result y p)
    first (induct y p) = F.induct (first y) (first p)
    second (induct y p) = G.induct (second y) (second p)
    holds (induct (together (_ , _) (_ , _) _) (together (refl , _) (refl , _) refl)) = holds d
    target = result x constant-path
    beta : Value (pair (Lines.Path V (left target) (first (induct x constant-path)) (first d))
                       (Lines.Path V (right target) (second (induct x constant-path)) (second d))
                       (over (relates target) (holds (induct x constant-path)) (holds d)))
    beta = together (Lines.witness V (left target) (first (induct x constant-path)) (first d) refl)
      (Lines.witness V (right target) (second (induct x constant-path)) (second d) refl) refl

  to-path : ∀ y → Value (Id y) → Value (Path y)
  first (to-path y p) = P.Bridge.id-to-path (first y) (first p)
  second (to-path y p) = Q.Bridge.id-to-path (second y) (second p)
  holds (to-path (together (_ , _) (_ , _) _) (together (refl , _) (refl , _) refl)) = refl

  to-id : ∀ y → Value (Path y) → Value (Id y)
  first (to-id y p) = P.Bridge.path-to-id (first y) (first p)
  second (to-id y p) = Q.Bridge.path-to-id (second y) (second p)
  holds (to-id (together (_ , _) (_ , _) _) (together (refl , _) (refl , _) refl)) = refl
