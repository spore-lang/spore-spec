{-# OPTIONS --safe --without-K #-}

module Cartesian.Filling where

open import Foundation
open import Cartesian.Faces using (Dim; act-dim)

private
  variable
    i : Level
    V X : Set

-- Work at one diagram. P witnesses an active side (e.g. Holds φ σ);
-- different witnesses may select different, overlapping side clauses.
record Box (A : Dim V → Set i) (P : Set) (r : Dim V) : Set i where
  field
    cap : A r
    wall : (t : Dim V) → P → A t
    attach : ∀ p → wall r p ≡ cap
    agree : ∀ t p q → wall t p ≡ wall t q
open Box

-- A composition operation is input, not a consequence of a coherent box.
-- Abstract only its target, leaving the source and all walls fixed.
record Composition (A : Dim V → Set i) (P : Set) : Set i where
  field
    compose : ∀ {r} → Box A P r → (s : Dim V) → A s
    same : ∀ {r} (b : Box A P r) → compose b r ≡ cap b
    on-wall : ∀ {r} (b : Box A P r) s p → compose b s ≡ wall b s p

  fill : ∀ {r} → Box A P r → (s : Dim V) → A s
  fill b = λ s → compose b s

  project : ∀ {r} (b : Box A P r) s → fill b s ≡ compose b s
  project b s = refl

  -- The source and target need not have been equal before substitution.
  diagonal : (σ : X → Dim V) (r s : Dim X) (b : Box A P (act-dim σ r)) →
             (e : act-dim σ r ≡ act-dim σ s) → fill b (act-dim σ s) ≡ subst A e (cap b)
  diagonal σ r s b = at-source
    where
      at-source : ∀ {t} (p : act-dim σ r ≡ t) → fill b t ≡ subst A p (cap b)
      at-source refl = same b

open Composition

-- Move the cap and every wall to the target fibre before homogeneous
-- composition. Only coe at identical coordinates has to be the identity.
module Dependent {V P : Set} {A : Dim V → Set i}
                 (coe : (r s : Dim V) → A r → A s)
                 (coe-same : ∀ r a → coe r r a ≡ a)
                 (hcom : (s : Dim V) → Composition (λ (_ : Dim V) → A s) P) where

  to-target : ∀ {r} → Box A P r → (s : Dim V) → Box (λ _ → A s) P r
  cap (to-target {r} b s) = coe r s (cap b)
  wall (to-target b s) t p = coe t s (wall b t p)
  attach (to-target {r} b s) p = cong (coe r s) (attach b p)
  agree (to-target b s) t p q = cong (coe t s) (agree b t p q)

  com : Composition A P
  compose com b s = compose (hcom s) (to-target b s) s
  same com {r} b = trans (same (hcom r) (to-target b r)) (coe-same r (cap b))
  on-wall com b s p = trans (on-wall (hcom s) (to-target b s) s p) (coe-same s (wall b s p))
