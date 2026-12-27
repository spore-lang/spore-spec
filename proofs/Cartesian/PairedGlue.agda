{-# OPTIONS --safe --without-K #-}

-- A Glue system in the binary interpretation. The witness on a
-- face contains both maps, both fibre contractions, the relation
-- and the translation of the equivalence proof. Recover them all.
module Cartesian.PairedGlue where

open import Foundation
open import Cartesian.Paired
open import Cartesian.PairedUnivalence using (module Pred; act)
open import Cartesian.Relations using (Rel) renaming (module Pair to Relations)
open import Cartesian.RelatedUnivalence using (module For)
open import Cartesian.PointedGlue using (Univalence)
open import Cartesian.GlueTerms using (module Over) renaming (module Reindex to Rebuild)
open import Cartesian.PointedEquiv using (identity)
open import Cartesian.Higher using (encode; decode; forth)
open import PathRules using (Rules)

module With (M : Rules) (V : Set) {i} (u : Univalence i) where
  open For M u using (module Same)

  -- Fix the target relation. After normalizing both ordinary
  -- equivalences there is still a higher choice of *source*
  -- relation and comparison. The entire space is contractible.
  module Fixed {X Y : Set i} (S : Rel X Y) where
    Data = Σ (Rel X Y) λ T → Same.E T S
    centre : Data
    centre = S , encode (Same.classify S S) refl
    all : ∀ d → centre ≡ d
    all (T , a) = trans (step T (decode (Same.classify T S) a))
      (cong (T ,_) (forth (Same.classify T S) a))
      where
        step : ∀ T (p : T ≡ S) → centre ≡ (T , encode (Same.classify T S) p)
        step .S refl = refl

  module Base {J} (B : Pair J i) where
    module X = Over M V (left B) using (System; module System; module AtRow; clause; read; form; Rows; module With)
    module Y = Over M V (right B) using (System; module System; module AtRow; clause; read; form; Rows; module With)
    module Common = Fixed (relates B) using (centre; all)

    module Row (α : J) where
      One = X.AtRow.Clause α
      Two = Y.AtRow.Clause α
      Joint : One × Two → Set (lsuc i)
      Joint (a , b) = Σ (Rel (fst (fst a)) (fst (fst b))) λ T →
        Relations.equivalences T (relates B) (snd (fst a)) (snd (fst b))
      Clause = Σ (One × Two) Joint

      Input : Clause → Value B → Set i
      Input (a , _) b = X.AtRow.Input α (fst a) (X.read (left B) (first b) α) ×
        Y.AtRow.Input α (snd a) (Y.read (right B) (second b) α)

      match : ∀ x y {a b} → X.AtRow.attach α x ≡ a → Y.AtRow.attach α y ≡ b →
        (d : Joint (a , b)) → _≡_ {A = Clause}
        ((X.AtRow.attach α x , Y.AtRow.attach α y) , Common.centre) ((a , b) , d)
      match x y refl refl d = cong ((X.AtRow.attach α x , Y.AtRow.attach α y) ,_) (Common.all d)

    read : (A : Pair J i) → Value (Pred.E V A B) → ∀ α → Row.Clause α
    read A e α = (X.clause (left A) (first e) α , Y.clause (right A) (second e) α) , relates A , holds e

    record System (P : J → Set) : Set (lsuc i) where
      field
        side : ∀ α → P α → Row.Clause α
        agrees : ∀ α p q → side α p ≡ side α q
    open System

    module Given {P} (s : System P) (h : ∀ α → Dec (P α)) where
      one : X.System P
      X.System.side one α p = fst (fst (side s α p))
      X.System.agrees one α p q = cong (fst ∘ fst) (agrees s α p q)
      two : Y.System P
      Y.System.side two α p = snd (fst (side s α p))
      Y.System.agrees two α p q = cong (snd ∘ fst) (agrees s α p q)
      module F = X.With u one h using (G; rows; equivalent; Partial; glue; unglue; local; extract; face; beta-marks; eta-marks)
      module G′ = Y.With u two h using (G; rows; equivalent; Partial; glue; unglue; local; extract; face; beta-marks; eta-marks)

      G = pair F.G G′.G (relates B)
      equivalent : Value (Pred.E V G B)
      equivalent = together F.equivalent G′.equivalent (snd Common.centre)
      face : ∀ α p → read G equivalent α ≡ side s α p
      face α p = Row.match α (F.rows α) (G′.rows α) (F.face α p) (G′.face α p) (snd (side s α p))

      unglue : Value G → Value B
      unglue g = act G B (Pred.project V G B equivalent) g
      Partial : Value B → Set i
      Partial b = F.Partial (first b) × G′.Partial (second b)
      glue : ∀ b → Partial b → Value G
      glue b (p , q) = together (F.glue (first b) p) (G′.glue (second b) q) (holds b)
      local : ∀ b → (∀ α p → Row.Input α (side s α p) b) → Partial b
      local b t = F.local (first b) (λ α p → fst (t α p)) , G′.local (second b) (λ α p → snd (t α p))
      extract : ∀ g → Partial (unglue g)
      extract g = F.extract (first g) , G′.extract (second g)

      beta : ∀ b t → unglue (glue b t) ≡ b
      beta b (p , q) = cong₂ (λ a c → together (fst (first b) , a) (fst (second b) , c) (holds b))
        (F.beta-marks (first b) p) (G′.beta-marks (second b) q)
      eta : ∀ g → glue (unglue g) (extract g) ≡ g
      eta g = cong₂ (λ a c → together (fst (first g) , a) (fst (second g) , c) (holds g))
        (F.eta-marks (first g)) (G′.eta-marks (second g))

  module Again {J K} (B : Pair J i) (δ : K → J) {P : J → Set} {Q : K → Set}
       (s : Base.System B P) (d : Base.System (pull δ B) Q)
       (h : ∀ α → Dec (P α)) (k : ∀ β → Dec (Q β))
       (f : ∀ β → P (δ β) → Q β) (g : ∀ β → Q β → P (δ β)) where
    B′ = pull δ B
    open Base.System
    module Old = Base.Given B s h using (G; equivalent; local; glue; unglue; beta; one; two)
    module New = Base.Given B′ d k using (G; equivalent; local; glue; unglue; beta; one; two)
    module X = Rebuild M V u (left B) δ Old.one New.one h k f g using (comparison; module Given; module New)
    module Y = Rebuild M V u (right B) δ Old.two New.two h k f g using (comparison; module Given; module New)

    restrict : ∀ {j} (A : Pair J j) → Value A → Value (pull δ A)
    restrict A a = together (fst (first a) , λ β → snd (first a) (δ β))
      (fst (second a) , λ β → snd (second a) (δ β)) (holds a)

    -- Compare the output type together with its projection and
    -- the full comparison of equivalences at the new base.
    Result = Σ (Pair K i) (λ T → Value (Pred.E V T B′))
    assemble : X.New.Rows → Y.New.Rows → Result
    assemble a b = pair (X.New.form a) (Y.New.form b) (relates B) ,
      together (identity (fst (left B)) , λ β → snd (a β))
        (identity (fst (right B)) , λ β → snd (b β)) (snd (Fixed.centre (relates B)))

    stable : (∀ β p q → side s (δ β) p ≡ side d β q) → _≡_ {A = Result}
      (pull δ Old.G , restrict (Pred.E V Old.G B) Old.equivalent) (New.G , New.equivalent)
    stable a = cong₂ assemble (X.comparison λ β p q → cong (fst ∘ fst) (a β p q))
      (Y.comparison λ β p q → cong (snd ∘ fst) (a β p q))

    module Given (b : Value B)
        (t : ∀ α p → Base.Row.Input B α (side s α p) b)
        (v : ∀ β q → Base.Row.Input B′ β (side d β q) (restrict B b))
        (e : ∀ β p q → _≡_ {A = Σ (Base.Row.Clause B′ β)
          (λ c → Base.Row.Input B′ β c (restrict B b))}
          (side s (δ β) p , t (δ β) p) (side d β q , v β q)) where
      private
        module F = X.Given (first b) (λ α p → fst (t α p)) (λ β q → fst (v β q))
          (λ β p q → cong (λ w → fst (fst (fst w)) , fst (snd w)) (e β p q)) using (Whole; joint)
        module H = Y.Given (second b) (λ α p → snd (t α p)) (λ β q → snd (v β q))
          (λ β p q → cong (λ w → snd (fst (fst w)) , snd (snd w)) (e β p q)) using (Whole; joint)
        pack : F.Whole → H.Whole → Σ (Pair K i) Value
        pack a c = fst (assemble (λ β → fst (a β)) (λ β → fst (c β))) ,
          together (fst (first b) , λ β → fst (snd (a β))) (fst (second b) , λ β → fst (snd (c β))) (holds b)

      intro : _≡_ {A = Σ (Pair K i) Value}
        (pull δ Old.G , restrict Old.G (Old.glue b (Old.local b t)))
        (New.G , New.glue (restrict B b) (New.local (restrict B b) v))
      intro = cong₂ pack F.joint H.joint
      elim : restrict B (Old.unglue (Old.glue b (Old.local b t))) ≡
        New.unglue (New.glue (restrict B b) (New.local (restrict B b) v))
      elim = trans (cong (restrict B) (Old.beta b (Old.local b t)))
        (sym (New.beta (restrict B b) (New.local (restrict B b) v)))
