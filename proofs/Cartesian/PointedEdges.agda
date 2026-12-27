{-# OPTIONS --safe --without-K #-}

-- Relative, not just absolute, representation by a fresh name.
-- Both endpoint equations are retained through all the changes
-- of coordinates. No discreteness assumption on either endpoint.
module Cartesian.PointedEdges where

open import Foundation
open import Cartesian.Faces using (Dim; var; end; bound)
open import Cartesian.Uniform using (World; fresh; use; res)
import Cartesian.Uniform as U₀
open import Cartesian.Decision using (Decide)
open import Cartesian.Higher using (Iso; iso; encode; decode; back; forth; compose; rebase)
open import Cartesian.Singular using (module Orders)
open import Cartesian.Pointed
open import Cartesian.PointedEquality using (module Lines)
open import Cartesian.ProbeTypes using (module Model)
open import Cartesian.Axis using (module Display)
open import Cartesian.FrozenProbe using (module Represent)
open import Cartesian.Presentation using (cells)
open import PathRules using (Rules; module Derived)

private
  variable
    i j : Level
    X J V : Set

module Edges (R : Rules) (V : Set) {J i} (A : Type J i) where
  open Derived R using (funext)
  open Lines V using (Path)
  H = snd (forget A)

  Table : Set i
  Table = Σ (fst A) λ z → ∀ α → Dim V → H α z

  side : Table → Bool → El A
  side (z , g) b = z , λ α → g α (end b)

  Boundary : El A → El A → Table → Set i
  Boundary a b t = (side t false ≡ a) × (side t true ≡ b)

  Row : fst A → Set i
  Row z = ∀ α → H α z
  Parts : Set i
  Parts = Σ (fst A) λ z → Row z × Row z × (∀ α → V → H α z)

  join : Parts → Table
  join (z , l , r , h) = z , λ α → λ where
    (end false) → l α
    (end true) → r α
    (var v) → h α v
  separate : Table → Parts
  separate (z , g) = z , (λ α → g α (end false)) , (λ α → g α (end true)) , λ α v → g α (var v)
  recover : ∀ t → snd (join (separate t)) ≡ snd t
  recover t = funext λ α → funext λ { (end false) → refl ; (end true) → refl ; (var v) → refl }

  split : Iso Table Parts
  split = iso separate join (λ t → cong (fst t ,_) (recover t)) (λ _ → refl)

  private
    Ends : El A → El A → Parts → Set i
    Ends a b (z , l , r , h) = ((z , l) ≡ a) × ((z , r) ≡ b)

    read : ∀ a b → Σ Parts (Ends a b) → El (Path A a b)
    read ._ ._ ((z , l , r , h) , refl , refl) = refl , h

    write : ∀ a b → El (Path A a b) → Σ Parts (Ends a b)
    write (x , l) (.x , r) (refl , h) = (x , l , r , h) , refl , refl

    back-to-parts : ∀ a b u → write a b (read a b u) ≡ u
    back-to-parts ._ ._ ((z , l , r , h) , refl , refl) = refl
    back-to-path : ∀ a b p → read a b (write a b p) ≡ p
    back-to-path (x , l) (.x , r) (refl , h) = refl

  classify : ∀ a b → Iso (Σ Table (Boundary a b)) (El (Path A a b))
  classify a b = compose (rebase split (Ends a b))
    (iso (read a b) (write a b) (back-to-parts a b) (back-to-path a b))

  -- A classified relative edge uses both endpoint attachments.
  -- Its interior readings live over the left shared endpoint.
  reads : ∀ a b t (l : side t false ≡ a) (r : side t true ≡ b) →
    encode (classify a b) (t , l , r) ≡
      (trans (sym (cong fst l)) (cong fst r) ,
       λ α v → subst (H α) (cong fst l) (snd t α (var v)))
  reads ._ ._ t refl refl = refl

module AtWorld (R : Rules) {V} (eq : Decide V) {X i}
               (A : Type (Model.Env R eq X) i) (w : World X) where
  open Derived R using (funext)
  open Model R eq using (at-probe)
  open Display R eq using (Place; object)
  P = pull (at-probe w) A
  L = object (forget (pull {V = Place X} fst A))
  axis = var (bound {X = U₀.Names w} tt)
  module F = Represent R eq (forget (pull {V = Place X} fst A)) using (rep; at-source′)
  module D = Edges R V P using (Table; side; Boundary; classify)

  Fresh = U₀.El L (fresh w) axis
  face : Fresh → Bool → El P
  face u b = res L (use {w = w} (end b)) {axis} refl u
  Edge : El P → El P → Set i
  Edge a b = Σ Fresh λ u → (face u false ≡ a) × (face u true ≡ b)

  change : Iso Fresh D.Table
  change = cells F.rep w (end false)
  agrees : ∀ u b → D.side (encode change u) b ≡ face u b
  agrees u b = F.at-source′ w (end b) u

  relative : ∀ a b → Iso (Edge a b) (El (Lines.Path V P a b))
  relative a b = compose shift (compose (rebase change (D.Boundary a b)) (D.classify a b))
    where
      recode : ∀ u → ((face u false ≡ a) × (face u true ≡ b)) ≡ D.Boundary a b (encode change u)
      recode u = cong₂ (λ l r → (l ≡ a) × (r ≡ b)) (sym (agrees u false)) (sym (agrees u true))
      convert : ∀ {S T : Set i} → S ≡ T → Iso S T
      convert refl = iso id id (λ _ → refl) (λ _ → refl)
      shift : Iso (Edge a b) (Σ Fresh (D.Boundary a b ∘ encode change))
      shift = convert (cong (Σ Fresh) (funext recode))

  module Higher a b = Orders (relative a b)
