{-# OPTIONS --safe --without-K #-}

-- One Cartesian diagram over a fixed typed heap. Eliminate the choice
-- of address before asking for composition of the equivalence fibre.
module Cartesian.Cells where

open import Foundation
open import PathRules using (Rules)
open import Purity.Reference using (module Store)
open import Purity.ReferencePath using (module Handles)
open import Cartesian.Faces using (Dim; act-dim; end)
open import Cartesian.Filling using (Box; Composition)
open Box

module Fixed (R : Rules) {i} {Ty : Set i} (El : Ty → Set i) (Γ : List Ty)
             {V P : Set} (A : Dim V → Set i) where
  open Store Ty El
  open Views.AtWorld R Γ
  open Handles R using (Equiv)

  Fibre : Slot Γ → Dim V → Set i
  Fibre s t = Equiv (El (tag Γ s)) (A t)

  Refs : Dim V → Set i
  Refs t = Handle (A t)

  -- A pointwise Box has no substitution data. Retain just what is
  -- needed from a wall at a fresh coordinate. Its slot specializes
  -- identically at each coordinate. It need not be given as the cap.
  record Uniform {r} (b : Box Refs P r) : Set where
    field
      slot : P → Slot Γ
      specialize : ∀ t p → slot p ≡ fst (wall b t p)

  module Split {r} (b : Box Refs P r) (u : Uniform b) where
    open Uniform u
    address = fst (cap b)

    fixed : ∀ t p → fst (wall b t p) ≡ address
    fixed t p = trans (sym (specialize t p)) (trans (specialize r p) (cong fst (attach b p)))

    private
      value : ∀ {t} (a : Refs t) → fst a ≡ address → Fibre address t
      value {t} (s , f) e = subst (λ x → Fibre x t) e f

      align : ∀ {t} {a c : Refs t} → a ≡ c → (e : fst a ≡ address) (d : fst c ≡ address) →
              value {t} a e ≡ value {t} c d
      align {t} {a} refl e d = cong (value {t} a) (discrete Γ e d)

      pair : ∀ {t} (a : Refs t) (s : Slot Γ) (e : fst a ≡ s) →
             (s , subst (λ x → Fibre x t) e (snd a)) ≡ a
      pair (s , f) .s refl = refl

    fibre-box : Box (Fibre address) P r
    cap fibre-box = snd (cap b)
    wall fibre-box t p = value {t} (wall b t p) (fixed t p)
    attach fibre-box p = align {r} (attach b p) (fixed r p) refl
    agree fibre-box t p q = align {t} (agree b t p q) (fixed t p) (fixed t q)

    -- Only the chosen slot needs a filler. No type in the heap is
    -- replaced and no command is executed while filling the handle.
    module Fill (K : Composition (Fibre address) P) where
      open Composition K using (fill; same; on-wall)

      result : ∀ t → Refs t
      result t = address , fill fibre-box t

      stable-slot : ∀ t → fst (result t) ≡ fst (cap b)
      stable-slot t = refl

      origin : result r ≡ cap b
      origin = cong (address ,_) (same fibre-box)

      side : ∀ t p → result t ≡ wall b t p
      side t p = trans (cong (address ,_) (on-wall fibre-box t p))
                       (pair {t} (wall b t p) address (fixed t p))

      diagonal : ∀ {X} (σ : X → Dim V) x (e : r ≡ act-dim σ x) →
                 result (act-dim σ x) ≡ subst Refs e (cap b)
      diagonal σ x = at-source
        where
          at-source : ∀ {t} (e : r ≡ t) → result t ≡ subst Refs e (cap b)
          at-source refl = origin

-- The substitution premise cannot simply be omitted. A raw Box can
-- switch between two cells of exactly the same type at an endpoint.
module Switching (R : Rules) where
  open import Cartesian.Faces using (var)
  open Store ⊤ (λ _ → Bool)
  Γ = tt ∷ tt ∷ []
  open Views.AtWorld R Γ
  module F = Fixed R (λ (_ : ⊤) → Bool) Γ {V = ⊤} {P = ⊤} (λ _ → Bool)

  choose : Dim ⊤ → Handle Bool
  choose (end true) = direct (inr (inl tt))
  choose (end false) = direct (inl tt)
  choose (var _) = direct (inl tt)

  box : Box F.Refs ⊤ (end false)
  cap box = choose (end false)
  wall box t _ = choose t
  attach box _ = refl
  agree box t _ _ = refl

  impossible : ¬ F.Uniform box
  impossible u = different (F.Split.fixed box u (end true) tt)
    where
      different : ¬ (fst (choose (end true)) ≡ fst (cap box))
      different ()
