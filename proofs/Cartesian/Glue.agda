{-# OPTIONS --safe --without-K #-}

module Cartesian.Glue where

open import Foundation
open import Cartesian.Faces using (Dim; end; var; act-dim; Cof; diagonal; either;
                                   Active; _+ᵈ_; Throughout)
open import Cartesian.Filling using (Box; Composition)
open Box

-- The last step of composition in Glue. On the face holding throughout
-- the line, G restricts to the given type, whose composition must be
-- respected. Extend the box by that entire filler before composing.
module Align {i} {V X P : Set} {G : Dim V → Set i}
             (φ : Cof (⊤ +ᵈ X)) (σ : X → Dim V)
             (candidate : Composition G (P ⊎ Throughout φ σ))
             (local : Throughout φ σ → Composition G P)
             (coherent : ∀ {r} (b : Box G P r) s h k →
               Composition.fill (local h) b s ≡ Composition.fill (local k) b s) where
  open Composition

  extend : ∀ {r} → Box G P r → Box G (P ⊎ Throughout φ σ) r
  cap (extend b) = cap b
  wall (extend b) s (inl p) = wall b s p
  wall (extend b) s (inr h) = fill (local h) b s
  attach (extend b) (inl p) = attach b p
  attach (extend b) (inr h) = same (local h) b
  agree (extend b) s (inl p) (inl q) = agree b s p q
  agree (extend b) s (inl p) (inr h) = sym (on-wall (local h) b s p)
  agree (extend b) s (inr h) (inl p) = on-wall (local h) b s p
  agree (extend b) s (inr h) (inr k) = coherent b s h k

  aligned : Composition G P
  compose aligned b = compose candidate (extend b)
  same aligned b = same candidate (extend b)
  on-wall aligned b s p = on-wall candidate (extend b) s (inl p)

  on-local : ∀ {r} (b : Box G P r) s h → fill aligned b s ≡ fill (local h) b s
  on-local b s h = on-wall candidate (extend b) s (inr h)

-- Work in one diagram, as in Cartesian.Filling. U denotes eligible
-- codes at one level. An active patch specifies the whole equivalence
-- into B, so agreeing just on the code or the forward map is insufficient.
module Derive {u e} {V : Set} (U : Set u) (_≃_ : U → U → Set e)
              (identity : ∀ A → A ≃ A) where
  Patch : U → Set (u ⊔ e)
  Patch B = Σ U (λ T → T ≃ B)

  Compatible : ∀ {B} {P : Set} → (P → Patch B) → Set (u ⊔ e)
  Compatible d = ∀ p q → d p ≡ d q

  -- Ask for extension only along kernel faces of this diagram.
  -- There is no composition operation for U among the inputs.
  record Gluing : Set (u ⊔ e) where
    field
      Glue : ∀ {B} (φ : Cof V) (d : Active φ var → Patch B) → Compatible d → U
      on-face : ∀ {B} (φ : Cof V) (d : Active φ var → Patch B) (c : Compatible d) p →
                Glue φ d c ≡ fst (d p)

  module Line (G : Gluing) {A B : U} (f : A ≃ B) where
    open Gluing G

    boundary : Dim V → Cof V
    boundary i = either (diagonal i (end false)) (diagonal i (end true))

    ends : (i : Dim V) → Active (boundary i) var → Patch B
    ends i (inl _) = A , f
    ends i (inr _) = B , identity B

    compatible : ∀ i → Compatible (ends i)
    compatible i (inl _) (inl _) = refl
    compatible i (inr _) (inr _) = refl
    compatible i (inl p) (inr q) with trans (sym p) q
    ... | ()
    compatible i (inr p) (inl q) with trans (sym p) q
    ... | ()

    to-path : Dim V → U
    to-path i = Glue (boundary i) (ends i) (compatible i)

    at-end : ∀ i h → to-path i ≡ fst (ends i h)
    at-end i = on-face (boundary i) (ends i) (compatible i)

    left : to-path (end false) ≡ A
    left = at-end (end false) (inl refl)

    right : to-path (end true) ≡ B
    right = at-end (end true) (inr refl)

  -- The side runs from the cap to the target. Glue needs the inverse
  -- direction. Reindex the codomain along the attachment to the cap.
  module Universe (G : Gluing) (β : Cof V) {r : Dim V}
                  (b : Box (λ _ → U) (Active β var) r)
                  (back : ∀ s p → wall b s p ≃ wall b r p)
                  (back-same : ∀ p → back r p ≡ identity (wall b r p)) where
    open Gluing G

    side : Dim V → Active β var → Patch (cap b)
    side s p = wall b s p , subst (wall b s p ≃_) (attach b p) (back s p)

    base : Patch (cap b)
    base = cap b , identity (cap b)

    -- Agreement on the overlap includes the witness, without UIP.
    on-diagonal : ∀ p → side r p ≡ base
    on-diagonal p = align (attach b p) (back-same p)
      where
        align : ∀ {A B} {f : A ≃ A} (a : A ≡ B) → f ≡ identity A →
                (A , subst (A ≃_) a f) ≡ (B , identity B)
        align refl refl = refl

    extent : Dim V → Cof V
    extent s = either β (diagonal r s)

    parts : (s : Dim V) → Active (extent s) var → Patch (cap b)
    parts s (inl p) = side s p
    parts s (inr _) = base

    -- Separate side clauses must agree as equivalences, not just as
    -- target types (Box.agree). The diagonal is handled here, not by
    -- requiring the caller to guess an extra wall.
    module Fill (agree-side : ∀ s → Compatible (side s)) where
      private
        unchanged : ∀ i → act-dim (var {X = V}) i ≡ i
        unchanged (end b) = refl
        unchanged (var x) = refl

        common : ∀ s p → Active (diagonal r s) var → side s p ≡ base
        common s p h with trans (sym (unchanged r)) (trans h (unchanged s))
        ... | refl = on-diagonal p

      compatible : ∀ s → Compatible (parts s)
      compatible s (inl p) (inl q) = agree-side s p q
      compatible s (inl p) (inr h) = common s p h
      compatible s (inr h) (inl p) = sym (common s p h)
      compatible s (inr _) (inr _) = refl

      fill : Dim V → U
      fill s = Glue (extent s) (parts s) (compatible s)

      on-wall : ∀ s p → fill s ≡ wall b s p
      on-wall s p = on-face (extent s) (parts s) (compatible s) (inl p)

      same : ∀ {s} → r ≡ s → fill s ≡ cap b
      same {s} h = on-face (extent s) (parts s) (compatible s) (inr (cong (act-dim var) h))

      -- A substitution may identify previously distinct coordinates.
      identified-ends : ∀ {X} (σ : X → Dim V) (x y : Dim X) → r ≡ act-dim σ x →
                        Active (diagonal x y) σ → fill (act-dim σ y) ≡ cap b
      identified-ends σ x y h eq = same (trans h eq)
