{-# OPTIONS --safe --without-K #-}

-- The same underlying table may describe two distinct type lines.
-- Attach the target using the path of codes, then classify the
-- relative table. Dropping this attachment would lose monodromy.
module Cartesian.EmbeddedPath where

open import Foundation
open import Cartesian.Decision using (Decide)
open import Cartesian.Faces using (Dim; end)
open import Cartesian.Pointed using (Type; El; U; pull)
open import Cartesian.PointedEdges using (module Edges)
open import Cartesian.PointedTransport using (module Run)
open import Cartesian.PointedEquality using (module Lines)
open import Cartesian.PointedKan using (module Cubes)
open import Cartesian.Uniform using (generic)
open import Cartesian.Higher using (Iso; encode; back)
open import Cartesian.Axis using (module Display)
open import Cartesian.ProbeTypes using (module Model)
open import PathRules using (Rules)

module For (R : Rules) {V} (eq : Decide V) {X i j k} {K : Set k}
    (F : K → Set i) (A : K → Type (Display.Place R eq X) j)
    (e : ∀ a → Iso (fst (A a)) (F a)) where
  open Model R eq using (Env)
  open Lines V using (Path)
  module T = Edges R V (U (Env X) j) using (Table; Boundary; side; classify; reads)
  module C = Run R eq {X} {j} using (through; coe; line; agrees; module Along)
  module L a = Cubes.For R eq (A a) using (cross)

  table : K → T.Table
  table a = fst (A a) , λ α d → snd (A a) (α , d)
  exact : ∀ a → C.line (table a) ≡ A a
  exact a = refl
  left right : K → Type (Env X) j
  left a = T.side (table a) false
  right a = T.side (table a) true

  Edge : K → K → Set (lsuc j)
  Edge a b = Σ T.Table (T.Boundary (left a) (right b))
  relative : ∀ {a b} → a ≡ b → Edge a b
  relative {a} p = table a , refl , cong right p
  path : ∀ {a b} → a ≡ b → El (Path (U (Env X) j) (left a) (right b))
  path {a} {b} p = encode (T.classify (left a) (right b)) (relative p)
  records : ∀ {a b} (p : a ≡ b) → fst (path p) ≡ cong (λ x → fst (A x)) p
  records {a} refl = cong fst (T.reads _ _ (table a) refl refl)

  convert : ∀ {a b} → a ≡ b → El (left a) → El (right b)
  convert {a} {b} p = C.coe (left a) (right b) (path p)

  -- Check the actual coe of the reconstructed table. The result
  -- compares the two complete values in the old higher space.
  follows : ∀ {a b} (p : a ≡ b) u →
    encode (e b) (fst (convert p u)) ≡ subst F p (encode (e a) (fst u))
  follows {a} refl u = cong (encode (e a) ∘ fst)
    (trans (cong (λ w → C.through (left a) (right a) w u)
      (back (T.classify (left a) (right a)) (relative refl))) (L.cross a generic u))

  via-id : ∀ {a b} (p : a ≡ b) u →
    encode (e b) (fst (C.Along.via-id (left a) (right b) (path p) u)) ≡
    subst F p (encode (e a) (fst u))
  via-id {a} {b} p u = trans (cong (encode (e b) ∘ fst)
    (trans (C.Along.bridge (left a) (right b) (path p) u)
      (sym (C.agrees (left a) (right b) (path p) u)))) (follows p u)
