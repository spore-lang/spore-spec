{-# OPTIONS --safe --without-K #-}

-- A genuine global divergent function. Merely having a divergent
-- program at each site would leave all matching comparisons open.
module Cartesian.Silent where

open import Foundation
open import Cartesian.Matching hiding (El; apply; call)
import Cartesian.Matching as M
open import Cartesian.Directed using (Chart; site)
open import Cartesian.FamilySpace using (module Space)
open import Cartesian.Uniform using (El; fill)
open import Cartesian.MatchingArrow using (module Programs; module Graph)
open import Cartesian.Container using (IsSet; SetAt; pair-at; ending; module SetRules)
open import PathRules using (Rules; module Derived)
open import Task.Tree using (Signature; Command)

private
  variable
    i j : Level

module Everywhere (R : Rules) (S : Signature) (commands : IsSet (Command S)) where
  open Programs R S commands
  open T using (Program; module Silent; silent-map; module Map)
  open SetRules R
  open Derived R using (funext)

  -- Uniqueness is needed only at the destination of the
  -- comparison. Neither its source nor the whole base is a set.
  private
    graph : ∀ {X : Set i} {Y : Set j} (f : X → Y) {y} → SetAt y →
            (a b : Graph.AtValue f y) → fst a ≡ fst b → a ≡ b
    graph f h (z , p) (.z , q) refl = cong (z ,_) (ending h p q)

    match : ∀ {Y : Set j} {J : Set} {X : J → Set j} (f : ∀ u → X u → Y)
              {a b : Σ Y λ y → ∀ u → Graph.AtValue (f u) y} → SetAt (fst b) →
              fst a ≡ fst b → (∀ u → fst (snd a u) ≡ fst (snd b u)) → a ≡ b
    match f {y , s} {.y , t} h refl e =
      cong (y ,_) (funext λ u → graph (f u) h (s u) (t u) (e u))

  record Witness (C : Frame) (A : Obj C i) (j : Level) (D : Over C A j) : Set (i ⊔ j) where
    field
      function : G C (arrow C A j D)
    result = M.apply C A j (protected C A j D) function
    field
      quiet : ∀ x → distribute C A j D x (Silent.z _) ≡ result x
      point : ∀ x → SetAt (result x)
      observes : ∀ p x → invoke C A j D p (read C (arrow C A j D) p function) x ≡ Silent.z _
  open Witness

  build : ∀ (C : Frame) (A : Obj C i) (j : Level) (D : Over C A j) → Witness C A j D
  function (build empty _ _ _) = only
  quiet (build empty _ _ _) _ = refl
  point (build empty _ _ _) _ = prop (λ _ _ → refl)
  observes (build empty _ _ _) ()
  function (build (layer C J) (A , H) j (D , V)) = function lower , λ u x a →
    Silent.z _ , trans (cong (distribute C A j D x) (silent-map fst)) (quiet lower x)
    where
      lower = build C A j D
  quiet (build (layer C J) (A , H) j (D , V)) (x , xs) =
    match down (point lower x)
      (trans (cong (distribute C A j D x) (silent-map fst)) (quiet lower x))
      (λ u → silent-map (pick u))
    where
      lower = build C A j D
      down : ∀ u → Program (Σ (Fibre C A j D x) (V u x (xs u))) → _
      down u z = distribute C A j D x (Map.lift fst z)
      pick : ∀ u → Fibre (layer C J) (A , H) j (D , V) (x , xs) →
                   Σ (Fibre C A j D x) (V u x (xs u))
      pick u (y , h) = y , h u
  point (build (layer C J) (A , H) j (D , V)) (x , xs) =
    pair-at low (pi-at λ u → pair-at (Silent.point _) (prop (ending low)))
    where
      low : SetAt (result (build C A j D) x)
      low = point (build C A j D) x
  observes (build (layer C J) (A , H) j (D , V)) (inl p) = observes (build C A j D) p
  observes (build (layer C J) (A , H) j (D , V)) (inr u) x = refl

  module Varying (C : Frame) {k} (I : Set k) (ends : Bool → I)
                 (shrink : ∀ s → ends false ≡ s) {X i} (J : Chart (category C) X)
                 (A : Space.Context R I ends shrink X → Obj C i)
                 (j : Level) (D : ∀ θ → Over C (A θ) j) where
    open Space R I ends shrink renaming (local to at-point) using ()
    open Lines.For C I ends shrink J A j D
    witness = λ θ → build C (A θ) j (D θ)
    section = λ p θ → read C (arrows θ) p (function (witness θ))
    module Run = Result.Global section
      (λ {p} {q} f θ → compatible C (arrows θ) p q f (function (witness θ)))
    open Run public using (input)

    remains : ∀ r φ w t (x : El Domain.object w t) ρ →
              call w t (fill (whole (input r φ)) w t) x ρ ≡ Silent.z _
    remains r φ w t x ρ = trans
      (cong (λ g → call w t g x ρ) (Run.retained r φ w t))
      (observes (witness (at-point w t ρ)) (site J w) (x ρ))

  -- For any concrete empty fibre, even a pure evaluator restricted
  -- to coherent global functions would give an element of that fibre.
  no-force : ∀ (C : Frame) (A : Obj C i) (j : Level) (D : Over C A j)
             (p : Site C) x → ¬ Member C A j D p x →
             ¬ (G C (arrow C A j D) → Member C A j D p x)
  no-force C A j D p x impossible extract = impossible (extract (function (build C A j D)))
