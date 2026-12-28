{-# OPTIONS --safe --without-K #-}

-- Separate coe from hcom. At the universe, a free homogeneous
-- composition remembers the cap even though free coercion may
-- use the target default. Compare com from these primitives to
-- the open rule on the actual dependent wall system.
module Cartesian.PointedComposition where

open import Foundation
open import Cartesian.Pointed using (Pointed; homogeneous; basepoint; at-point; U; Type; point)
open import Cartesian.Filling using (Box; Composition; module Dependent)
open import Cartesian.OpenBox using (module Row)
open import Cartesian.Faces using (Dim)
open import Cartesian.Decision using (Decide; decided; module Test)
open Box
open Composition

private
  variable
    i : Level
    P Q : Set

module Operations {V} (eq : Decide V) where
  open Test eq using (coord?)

  module Fixed (H : Pointed i) where
    X = fst H
    System : Set → Dim V → Set _
    System P r = Box (λ _ → X) P r

    hcom : Dec P → Composition (λ (_ : Dim V) → X) P
    compose (hcom (yes p)) b s = wall b s p
    compose (hcom (no _)) {r} b s with coord? r s
    ... | yes _ = cap b
    ... | no _ = homogeneous H (cap b)
    same (hcom (yes p)) b = attach b p
    same (hcom (no _)) {r} b with coord? r r
    ... | yes _ = refl
    ... | no n = abort (n refl)
    on-wall (hcom (yes p)) b t q = agree b t p q
    on-wall (hcom (no n)) b t q = abort (n q)

    free : ∀ {r} h (b : System P r) t → ¬ P → ¬ (r ≡ t) →
           compose (hcom h) b t ≡ homogeneous H (cap b)
    free (yes p) b t m n = abort (m p)
    free {r = r} (no _) b t m n with coord? r t
    ... | yes e = abort (n e)
    ... | no _ = refl

    -- Comparison of independent decisions includes substitutions
    -- which first force the diagonal or a side.
    stable : ∀ {r} (b : System P r) (c : System Q r) (f : P → Q) (g : Q → P) →
      cap b ≡ cap c → (∀ t p → wall b t p ≡ wall c t (f p)) →
      ∀ h k t → compose (hcom h) b t ≡ compose (hcom k) c t
    stable b c f g a d (yes p) k t = trans (d t p) (sym (on-wall (hcom k) c t (f p)))
    stable b c f g a d (no m) (yes q) t = abort (m (g q))
    stable {r = r} b c f g a d (no m) (no n) t with coord? r t
    ... | yes _ = a
    ... | no _ = cong (homogeneous H) a

  module Along (H : Dim V → Pointed i) where
    X = λ t → fst (H t)

    coe : ∀ r s → X r → X s
    coe r s a with coord? r s
    ... | yes p = subst X p a
    ... | no _ = basepoint (H s)

    initial : ∀ r a → coe r r a ≡ a
    initial r a with coord? r r
    ... | yes p = cong (λ q → subst X q a) (decided coord? p refl)
    ... | no n = abort (n refl)

    free : ∀ r s a → ¬ (r ≡ s) → coe r s a ≡ basepoint (H s)
    free r s a n with coord? r s
    ... | yes e = abort (n e)
    ... | no _ = refl

    module With {P} (h : Dec P) where
      open Dependent {P = P} {A = X} coe initial (λ t → Fixed.hcom (H t) h) public
      unconstrained : ∀ {r} (b : Box X P r) s → ¬ P → ¬ (r ≡ s) →
                      compose com b s ≡ basepoint (H s)
      unconstrained {r} b s m n = trans (Fixed.free (H s) h (to-target b s) s m n)
        (trans (cong (homogeneous (H s)) (free r s (cap b) n)) (at-point (H s)))

  -- Compare coercions in two independently supplied pointwise
  -- presentations. This law does not need equality of whole lines.
  natural : {F G : Dim V → Pointed i} (p : ∀ t → F t ≡ G t) → ∀ r s a →
    subst fst (p s) (Along.coe F r s (subst fst (sym (p r)) a)) ≡ Along.coe G r s a
  natural {F = F} {G} p r s a = by (coord? r s)
    where
      back : ∀ {X Y : Pointed _} (q : X ≡ Y) y → subst fst q (subst fst (sym q) y) ≡ y
      back refl y = refl
      fixed : ∀ {X Y : Pointed _} (q : X ≡ Y) → subst fst q (basepoint X) ≡ basepoint Y
      fixed refl = refl
      at-source : ∀ t → r ≡ t →
        subst fst (p t) (Along.coe F r t (subst fst (sym (p r)) a)) ≡ Along.coe G r t a
      at-source .r refl = trans (cong (subst fst (p r)) (Along.initial F r _))
        (trans (back (p r) a) (sym (Along.initial G r a)))
      by : Dec (r ≡ s) →
        subst fst (p s) (Along.coe F r s (subst fst (sym (p r)) a)) ≡ Along.coe G r s a
      by (yes e) = at-source s e
      by (no n) = trans (cong (subst fst (p s)) (Along.free F r s _ n))
        (trans (fixed (p s)) (sym (Along.free G r s a n)))

  module AtSource {i} {Z : Set i} (H : Dim V → Z → Pointed i)
                  (r : Dim V) (z : Z) (a : fst (H r z)) where
    module S = Row.AtSource eq H r z a using (System; read; solve; initial; same; free; applied; module System)
    module A = Along (λ t → H t z) using (X; coe; module With)

    -- Align each wall by the actual attachment, before moving
    -- it to the target fibre. No UIP for the shared parameter.
    aligned : S.System P → Box A.X P r
    cap (aligned b) = a
    wall (aligned b) t p = S.read (S.System.side b p) t
    attach (aligned b) p = S.initial (S.System.side b p)
    agree (aligned b) t p q = cong (λ u → S.read u t) (S.System.agree b p q)

    computes : ∀ (b : S.System P) h t → compose (A.With.com h) (aligned b) t ≡ S.solve b h t
    computes b h t = by h (coord? r t)
      where
        by : Dec _ → Dec (r ≡ t) → compose (A.With.com h) (aligned b) t ≡ S.solve b h t
        by (yes p) _ = trans (on-wall (A.With.com h) (aligned b) t p) (sym (S.applied b h t p))
        by (no m) (no n) = trans (A.With.unconstrained h (aligned b) t m n) (sym (S.free b h t m n))
        by (no m) (yes e) = at-cap t e
          where
            at-cap : ∀ u → r ≡ u → compose (A.With.com h) (aligned b) u ≡ S.solve b h u
            at-cap .r refl = trans (same (A.With.com h) (aligned b)) (sym (S.same b h))

    empty : (b : S.System ⊥) → ∀ t → A.coe r t a ≡ S.solve b (no id) t
    empty b t with coord? r t
    ... | yes _ = refl
    ... | no _ = refl
