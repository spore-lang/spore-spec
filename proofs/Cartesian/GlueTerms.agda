{-# OPTIONS --safe --without-K #-}

-- Interpret the type former, introduction and elimination together.
-- A single row comes from the actual internal equivalence type.
-- The same construction also works with a type given only locally.
module Cartesian.GlueTerms where

open import Foundation
open import Cartesian.Pointed hiding (computes)
open import Cartesian.PointedEquiv using (maps; apply; module Internal; identity)
open import Cartesian.PointedGlue using (Univalence; module Row; module Shared)
open import Cartesian.Higher using (Iso; encode; decode; forth; back)
open import PathRules using (Rules; module Derived)

module Over (R : Rules) (V : Set) {J i} (B : Type J i) where
  open Derived R using (funext)
  open Internal V using (module Pair)
  module AtRow (α : J) = Row V (snd B α) using
    (Base; Normal; Clause; Input; Relative; project; plain; attach; module With)

  -- The global and local parts of the input are restrictions of
  -- one and the same equivalence, including its fibre contraction.
  clause : (T : Type J i) → El (Pair.E T B) → ∀ α → AtRow.Clause α
  clause T (e , k) α = (fst T , e) , snd T α , k α
  read : (A : Type J i) → El A → ∀ α → Σ (fst A) λ z → snd (forget A) α z
  read A (z , v) α = z , v α
  acts : ∀ T e x α → Row.forward V (snd B α) (clause T e α) (read T x α) ≡
    read B (apply T B (Pair.project T B e) x) α
  acts T e x α = refl

  Rows = ∀ α → AtRow.Normal α
  form : Rows → Type J i
  form d = fst B , λ α → fst (d α)
  map-out : ∀ d → El (maps (form d) B)
  map-out d = id , λ α → AtRow.project α (d α)
  project : ∀ d → El (form d) → El B
  project d = apply (form d) B (map-out d)

  record System (P : J → Set) : Set (lsuc i) where
    field
      side : ∀ α → P α → AtRow.Clause α
      agrees : ∀ α p q → side α p ≡ side α q
  open System

  module With (u : Univalence i) {P : J → Set} (s : System P) (h : ∀ α → Dec (P α)) where
    module Part (α : J) = AtRow.With.Face α u (side s α)
      using (select; Part; given; active; inspect; insert; beta; eta; on-all; view)

    rows : Rows
    rows α = Part.select α (h α)
    G = form rows
    unglue = project rows
    face : ∀ α p → AtRow.attach α (rows α) ≡ side s α p
    face α = Part.active α (agrees s α) (h α)

    Partial : El B → Set i
    Partial b = ∀ α → Part.Part α (h α) (read B b α)
    local : ∀ b → (∀ α p → AtRow.Input α (side s α p) (read B b α)) → Partial b
    local b t α = Part.given α (h α) (read B b α) (t α)

    data-in : ∀ b → Partial b → ∀ α → AtRow.Relative α (rows α) (read B b α)
    data-in b t α = Part.insert α (h α) (read B b α) (t α)
    glue : ∀ b → Partial b → El G
    glue b t = fst b , λ α → fst (data-in b t α)

    -- This equality is in the model's metatheory, not its weak Path.
    beta-marks : ∀ b t → snd (unglue (glue b t)) ≡ snd b
    beta-marks b t = funext λ α → snd (data-in b t α)
    beta : ∀ b t → unglue (glue b t) ≡ b
    beta b t = cong (fst b ,_) (beta-marks b t)
    on-face : ∀ b t α → Part.inspect α (h α) (read B b α) (data-in b t α) ≡ t α
    on-face b t α = Part.beta α (h α) (read B b α) (t α)

    extract : ∀ g → Partial (unglue g)
    extract g α = Part.inspect α (h α) (read B (unglue g) α) (snd g α , refl)
    eta-marks : ∀ g → snd (glue (unglue g) (extract g)) ≡ snd g
    eta-marks g = funext λ α →
      cong fst (Part.eta α (h α) (read B (unglue g) α) (snd g α , refl))
    eta : ∀ g → glue (unglue g) (extract g) ≡ g
    eta g = cong (fst g ,_) (eta-marks g)

    -- In particular the map has the internal isEquiv witness
    -- even when the projection is not bijective on local data.
    equivalent : El (Pair.E G B)
    equivalent = identity (fst B) , λ α → snd (rows α)
    underlying : Pair.project G B equivalent ≡ map-out rows
    underlying = refl

    computes : ∀ α p → clause G equivalent α ≡ side s α p
    computes = face

-- Rebuild the system on the substituted probes. Equality of the
-- packed result keeps G and its term together during comparison.
module Reindex (R : Rules) (V : Set) {J L i} (u : Univalence i) (B : Type J i) (δ : L → J)
               {P : J → Set} {Q : L → Set}
               (s : Over.System R V B P) (d : Over.System R V (pull δ B) Q)
               (h : ∀ α → Dec (P α)) (k : ∀ β → Dec (Q β))
               (f : ∀ β → P (δ β) → Q β) (g : ∀ β → Q β → P (δ β)) where
  open Derived R using (funext)
  open Over.System
  B′ = pull δ B
  module Old = Over R V B using (read; module AtRow; module With)
  module New = Over R V B′ using (read; Rows; form; project; module AtRow; module With)
  module A = Old.With u s h using (rows; G; local; glue; unglue)
  module C = New.With u d k using (rows; G; local; glue; unglue)
  module Both β = Row.With.Reindex V (snd B′ β) u (side s (δ β)) (side d β) (f β) (g β)
    using (stable; joint)

  restrict : (T : Type J i) → El T → El (pull δ T)
  restrict T (x , a) = x , λ β → a (δ β)
  comparison : (∀ β p q → side s (δ β) p ≡ side d β q) →
               _≡_ {A = New.Rows} (λ β → A.rows (δ β)) C.rows
  comparison a = funext λ β → Both.stable β (a β) (h (δ β)) (k β)
  stable : (∀ β p q → side s (δ β) p ≡ side d β q) → pull δ A.G ≡ C.G
  stable a = cong New.form (comparison a)
  projection : ∀ x → restrict B (A.unglue x) ≡ New.project (λ β → A.rows (δ β)) (restrict A.G x)
  projection x = refl

  module Given (b : El B)
      (t : ∀ α p → Old.AtRow.Input α (side s α p) (Old.read B b α))
      (v : ∀ β q → New.AtRow.Input β (side d β q) (Old.read B b (δ β)))
      (e : ∀ β p q → _≡_ {A = Σ (New.AtRow.Clause β) (λ c → New.AtRow.Input β c (Old.read B b (δ β)))}
        (side s (δ β) p , t (δ β) p) (side d β q , v β q)) where
    Whole = ∀ β → Σ (New.AtRow.Normal β) λ n → New.AtRow.Relative β n (Old.read B b (δ β))
    pack : Whole → Σ (Type L i) El
    pack a = New.form (λ β → fst (a β)) , (fst b , λ β → fst (snd (a β)))
    joint : _≡_ {A = Whole}
      (λ β → A.rows (δ β) , Old.With.data-in u s h b (A.local b t) (δ β))
      (λ β → C.rows β , New.With.data-in u d k (restrict B b) (C.local (restrict B b) v) β)
    joint = funext λ β → Both.joint β (Old.read B b (δ β)) (t (δ β)) (v β)
      (e β) (h (δ β)) (k β)

    intro : _≡_ {A = Σ (Type L i) El}
      (pull δ A.G , restrict A.G (A.glue b (A.local b t)))
      (C.G , C.glue (restrict B b) (C.local (restrict B b) v))
    intro = cong pack joint

    elim : restrict B (A.unglue (A.glue b (A.local b t))) ≡
      C.unglue (C.glue (restrict B b) (C.local (restrict B b) v))
    elim = trans (cong (restrict B) (Old.With.beta u s h b (A.local b t)))
      (sym (New.With.beta u d k (restrict B b) (C.local (restrict B b) v)))
