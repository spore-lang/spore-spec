{-# OPTIONS --safe --without-K #-}

-- The two models use different representations of a runtime
-- function. Their applications agree on the entire execution,
-- including every truncation path, after reading the result.
module Cartesian.EmbeddedApplication where

open import Foundation
open import Cartesian.Uniform using (World; Coord; El; Names; Tube; Filler; fill)
open import Cartesian.Dependent using (Fib)
open import Cartesian.Higher using (Iso; iso; encode; decode; compose)
open import Cartesian.Presentation using (put; at; tube; get)
open import Cartesian.Axis using (module Display)
open import Cartesian.Container using (IsSet)
open import Cartesian.Decision using (Decide)
open import Cartesian.Pointed using (basepoint)
open import Cartesian.PointedKan using (module Cubes)
open import Cartesian.Traces using (module Trees)
open import Cartesian.Leaves using (module Control)
open import Cartesian.FamilySpace using (module Space)
open import Cartesian.InternalArrow using (module Internal)
import Cartesian.Embedding as E
import Cartesian.EmbeddedProducts as P
import Cartesian.Singular as Sing
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules; module Derived)

module For (M : Rules) {V} (eq : Decide V) {k} (I : Set k) (ends : Bool → I)
    (shrink : ∀ s → ends false ≡ s) (S : Signature) (s : IsSet (Command S)) where
  open Derived M using (funext)
  open Trees M S s using (Program; module Map; map-compose)
  open Control M S s using (module Change; module Colour)
  open Display M eq using (read)
  open Space M I ends shrink using (Context; path; local)
  open Sing.Cubes M I ends shrink using (Shape)
  open Internal M S s I ends shrink using (Arrow; transport-program) renaming (module For to Earlier)
  open E.For M eq I ends shrink using (Image; code; shared; module AtPoint)
  open P.For M eq I ends shrink using (Branch; family; labels; contract; module Runtime)

  module AtValue {X i j k′ l} {F : Context X → Set i} (A : Image F k′)
      (G : ∀ a → F a → Set j) (D : Branch A G l) (a : Context X) where
    module R = Runtime S s A G D using (representation; beta)
    module Dom = AtPoint F A a using (rep; module U)
    module Arr = AtPoint (Arrow F G) R.representation a using (rep; module U; whole; module Box; recovers)
    module Old = Earlier F G using (call; follows; line; whole; total)
    module New = Cubes.Program M eq (code A a) (family D a) S s using (call; returns)
    Output : Σ (Context X) F → Set j
    Output z = G (fst z) (snd z)

    module Given (w : World X) (t : Coord w) (x : El Dom.U.line w t) where
      source = encode (shared A a) (fst x)
      input = at (put Dom.rep) w t x
      domain = Fib New.returns w t x
      private
        mark : ∀ y → domain
        mark y = y , λ ρ → basepoint (snd (family D a) (read w t ρ) (fst x) (snd x ρ) y)
        undo : (u : domain) → mark (fst u) ≡ u
        undo (y , v) = cong (y ,_) (funext λ ρ →
          contract D a (read w t ρ) (fst x) (snd x ρ) y (v ρ))

      result : Iso domain (G a source)
      result = compose (iso fst mark undo (λ _ → refl)) (labels D a (fst x))

      first : ∀ g → Map.lift (encode result) (New.call w t g x) ≡
        encode (shared R.representation a) (fst g) source
      first g = trans (Change.map-write (encode result)
        (fst (fst g (fst x)) , λ l → snd (fst g (fst x)) l , λ ρ → snd g ρ (fst x) (snd x ρ) l))
        (sym (R.beta a (fst g) (fst x)))

      module AtProbe (p : Shape (Names w)) where
        q = path a (local w t p)
        follow = subst Output (Old.total q source)
        project : domain → G (local w t p) (input p)
        project = follow ∘ encode result
        application : ∀ g → Map.lift project (New.call w t g x) ≡
          Old.call w t (at (put Arr.rep) w t g) input p
        application g =
          let h = encode (shared R.representation a) (fst g)
          in trans (sym (map-compose (encode result) follow (New.call w t g x)))
            (trans (cong (Map.lift follow) (first g))
              (sym (trans (Old.follows q h source)
                (transport-program Output (Old.total q source) (h source)))))

        private
          compare : ∀ g h → at (put Arr.rep) w t g ≡ h →
            Map.lift project (New.call w t g x) ≡ Old.call w t h input p
          compare g ._ refl = application g

        filled : ∀ {r φ} (b : Tube Arr.U.line r φ) (d : Filler b) →
          Map.lift project (New.call w t (fill d w t) x) ≡
          Old.call w t (fill (Old.whole (tube (put Arr.rep) b)) w t) input p
        filled b d = compare (fill d w t) (fill (Old.whole (tube (put Arr.rep) b)) w t)
          (Arr.Box.preserves b d w t)

        recovered : ∀ {r φ} (b : Tube Old.line r φ) →
          Map.lift project (New.call w t (fill (Arr.whole (tube (get Arr.rep) b)) w t) x) ≡
          Old.call w t (fill (Old.whole b) w t) input p
        recovered b = compare (fill (Arr.whole (tube (get Arr.rep) b)) w t)
          (fill (Old.whole b) w t) (Arr.recovers b w t)
