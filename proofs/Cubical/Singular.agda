{-# OPTIONS --safe --cubical #-}

-- Realize the auxiliary probes in the univalent model. The lattice
-- operation in shrink is part of this model, never a Spore substitution.
module Cubical.Singular where

open import Foundation
open import Cartesian.Faces using (end; _+ᵈ_; free; bound; surface; const)
open import Cartesian.Higher using (Iso; iso; decode; compose)
open import Cartesian.Singular using (module Cubes)
import Cartesian.FamilySpace as Families
import Cartesian.Uniform as U
open import Cartesian.Filling using (Box)
open import Cubical.Identity using (Path; PathP; _∧_)
open import Cubical.Kernel using (model; module Bridge)
open import Cubical.Glue using (negation; to-path; distinct-loops; flip-via-id)
open import Cubical.Erasure using (Empty)
open Bridge using (path-to-id; funext)

data Segment : Set where
  left right : Segment
  line : Path left right

ends : Bool → Segment
ends false = left
ends true = right

shrink : ∀ x → Path left x
shrink left _ = left
shrink right r = line r
shrink (line i) r = line (i ∧ r)

module Space = Cubes model Segment ends (λ x → path-to-id (shrink x))
open Space using (Shape)

-- A line of sections of a varying family is a dependent path with
-- its actual endpoints. Both endpoints of the eta homotopy are fixed.
module Lines {i} (F : Segment → Set i) where
  Edge : F left → F right → Set i
  Edge x y = PathP (λ r → F (line r)) x y

  Section = (s : Segment) → F s
  Data = Σ (F left) λ x → Σ (F right) λ y → Edge x y

  read : Section → Data
  read g = g left , g right , λ r → g (line r)

  extend : Data → Section
  extend (x , y , p) left = x
  extend (x , y , p) right = y
  extend (x , y , p) (line r) = p r

  recover : (g : Section) (s : Segment) → Path (extend (read g) s) (g s)
  recover g left _ = g left
  recover g right _ = g right
  recover g (line r) _ = g (line r)

  relative : Iso Section Data
  relative = iso read extend (λ g → path-to-id (λ i s → recover g s i)) (λ _ → refl)

-- One fresh coordinate, relative to every remaining coordinate.
-- Extending and then reading either face computes definitionally.
module Fresh (V : Set) {j} (T : Set j) where
  more = ⊤ +ᵈ V
  Cube = Shape V → T
  module E = Lines (λ _ → Cube)

  insert : Segment → Shape V → Shape more
  insert s p (bound _) = s
  insert s p (free x) = p x

  split : Iso (Shape more → T) (Segment → Cube)
  split = iso (λ f s p → f (insert s p)) (λ h u → h (u (bound tt)) (u ∘ free))
              (λ f → funext λ p → cong f (funext (join p))) (λ _ → refl)
    where
      join : ∀ (p : Shape more) v → insert (p (bound tt)) (p ∘ free) v ≡ p v
      join p (bound tt) = refl
      join p (free x) = refl

  edge : Iso (Shape more → T) (Σ Cube λ x → Σ Cube λ y → Path x y)
  edge = compose split E.relative

  if-end : Bool → Cube → Cube → Cube
  if-end false x _ = x
  if-end true _ y = y

  face : ∀ x y p b → decode edge (x , y , p) ∘ insert (ends b) ≡ if-end b x y
  face x y p false = refl
  face x y p true = refl

-- In particular one cannot determine a line of types by its ends.
module Detect where
  module E = Lines (λ _ → Set)

  twisted plain : Segment → Set
  twisted = E.extend (Bool , Bool , to-path negation)
  plain _ = Bool

  different : Path (λ r → plain (line r)) (λ r → twisted (line r)) → Empty
  different = distinct-loops

-- The contractible parameter space must not erase transport around
-- the resulting loop of types. Compute an actual empty-sided box.
module FamiliesAt = Families.Space model Segment ends (λ x → path-to-id (shrink x))

module CartesianFlip where
  module M = FamiliesAt
  F : M.Context ⊥ → Set
  F a = Detect.twisted (snd a)
  module L = M.Family F
  open Box

  input : U.Tube L.line (end false) (surface (const false))
  cap (U.box input w) _ = true
  wall (U.box input w) t ()
  attach (U.box input w) ()
  agree (U.box input w) t ()
  U.base-res input {w} {v} f = funext λ p →
    let a = Space.specialize (U.env w) (Space.specialize (U.ren f) p)
        b = Space.specialize (U.env v) p
        e = funext {f = a} {g = b} λ ()
    in trans (L.along (cong (_, left) e) true) (stays e)
    where
      stays : ∀ {a b : Space.Shape ⊥} (e : a ≡ b) → subst F (cong (_, left) e) true ≡ true
      stays refl = refl
  U.wall-res input f e ()

  flipped : U.fill (L.whole input) U.generic (end true) Space.origin ≡ false
  flipped = trans (L.along (path-to-id (λ r → Space.origin , line r)) true)
                  (path-to-id flip-via-id)
