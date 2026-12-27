{-# OPTIONS --safe --without-K #-}

-- Function extensionality for PURE products respects arbitrary
-- higher relations. The equalities compared here include their
-- prescribed actions on every pair of related inputs.
module Cartesian.PairedFunction where

open import Foundation
open import Cartesian.Paired hiding (r)
open import Cartesian.PairedEquality using (module From)
open import Cartesian.Relations using (over)
open import Cartesian.PointedEquality using (module Lines; module Based)
import Cartesian.Pointed as T
import Cartesian.RelatedFunction as RF
open import Cartesian.Higher using (Iso; iso; encode; decode; back; forth; compose)
open import PathRules using (Rules)

-- Pointwise Id premises use the actual Id.to_path operation
-- at the argument, before applying path extensionality.
module Inputs (M : Rules) (V : Set) {J i j} (A : T.Type J i) (D : T.Family A j)
              (f g : T.El (T.product A D)) where
  module Local (α : J) (x : fst A) (a : snd (T.forget A) α x) where
    B : T.Type ⊤ j
    B = fst D x , λ _ → snd D α x a
    before : T.El B
    before = fst f x , λ _ → snd f α x a
    after : T.El B
    after = fst g x , λ _ → snd g α x a
    module I = Based B before using (identity; module Lines)
    code = snd I.identity tt (fst g x) (snd g α x a)

  ids : T.Family A j
  ids = (λ x → fst f x ≡ fst g x) , Local.code
  module F = Lines.Function V M A D f g using (at-input)
  convert : T.El (T.product A ids) → T.El (T.product A F.at-input)
  convert (p , h) = p , λ α x a → snd (Local.I.Lines.Bridge.id-to-path α x a V
    (Local.after α x a) (p x , λ _ → h α x a)) tt

module For (M : Rules) (V : Set) {J i j} (A : Pair J i) (B : FamilyAt A j)
           (f g : Value (Π A B)) where
  C = Π A B
  P = From.Path V C f g
  module X = Lines.Function V M (left A) (L B) (first f) (first g) using (at-input; pointwise)
  module Y = Lines.Function V M (right A) (R B) (second f) (second g) using (at-input; pointwise)
  paths : FamilyAt A j
  paths = family X.at-input Y.at-input λ x y r → over (D B x y r) (holds f x y r) (holds g x y r)
  E = Π A paths

  private
    Match : (A : Pair J (i ⊔ j)) → T.El (left A) → T.El (right A) → Set (i ⊔ j)
    Match A u v = relates A (fst u) (fst v)

    unpack : ∀ H → Iso (Value H) (RF.Total (Match H))
    encode (unpack H) d = (first d , second d) , holds d
    decode (unpack H) ((x , y) , d) = together x y d
    back (unpack H) _ = refl
    forth (unpack H) _ = refl

    pack = iso (decode (unpack E)) (encode (unpack E)) (forth (unpack E)) (back (unpack E))

    module Fibre = RF.For.AtInputs M (relates A) (D B) (fst (first f)) (fst (second f))
      (holds f) using (steps)

  correspondence : Iso (Value P) (Value E)
  correspondence = compose (unpack P) (compose
    (RF.lift (Match P) (Match E) X.pointwise Y.pointwise
      (λ u v → Fibre.steps (holds g) (fst u) (fst v))) pack)

  pointwise : Value P → Value E
  pointwise = encode correspondence
  extensionality : Value E → Value P
  extensionality = decode correspondence

  module U = Inputs M V (left A) (L B) (first f) (first g) using (ids; convert)
  module W = Inputs M V (right A) (R B) (second f) (second g) using (ids; convert)
  ids : FamilyAt A j
  ids = family U.ids W.ids (D paths)
  convert : Value (Π A ids) → Value E
  convert e = together (U.convert (first e)) (W.convert (second e)) (holds e)

  id-funext : Value (Π A ids) → Value (From.Id V C f g)
  id-funext e = From.to-id V C f g (extensionality (convert e))
