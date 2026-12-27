{-# OPTIONS --safe --without-K #-}

-- Function extensionality for PURE products respects arbitrary
-- higher relations. The equalities compared here include their
-- prescribed actions on every pair of related inputs.
module Cartesian.PairedFunction where

open import Foundation
open import Cartesian.Paired hiding (r)
open import Cartesian.PairedEquality using (module From)
open import Cartesian.Relations using (over; move)
open import Cartesian.PointedEquality using (module Lines; module Based)
import Cartesian.Pointed as T
open import Cartesian.Coherence using (module Functions)
open import Cartesian.Higher using (encode; decode)
open import PathRules using (Rules; module Derived)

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
  open Derived M using (funext)
  C = Π A B
  P = From.Path V C f g
  module X = Lines.Function V M (left A) (L B) (first f) (first g) using (at-input; pointwise)
  module Y = Lines.Function V M (right A) (R B) (second f) (second g) using (at-input; pointwise)
  module X₀ = Functions.Paths M (fst (first f)) using (point; realize)
  module Y₀ = Functions.Paths M (fst (second f)) using (point; realize)

  paths : FamilyAt A j
  paths = family X.at-input Y.at-input λ x y r → over (D B x y r) (holds f x y r) (holds g x y r)
  E = Π A paths

  private
    moves : ∀ {a b} (p : fst (first f) ≡ a) (q : fst (second f) ≡ b) x y r →
      move (relates C) p q (holds f) x y r ≡ move (D B x y r) (X₀.point p x) (Y₀.point q y) (holds f x y r)
    moves refl refl x y r = refl

  pointwise : Value P → Value E
  first (pointwise e) = encode X.pointwise (first e)
  second (pointwise e) = encode Y.pointwise (second e)
  holds (pointwise e) x y r =
    trans (sym (moves (fst (first e)) (fst (second e)) x y r)) (cong (λ h → h x y r) (holds e))

  extensionality : Value E → Value P
  first (extensionality e) = decode X.pointwise (first e)
  second (extensionality e) = decode Y.pointwise (second e)
  holds (extensionality e) = funext λ x → funext λ y → funext λ r →
    trans (moves (fst p) (fst q) x y r)
      (trans (cong₂ (λ h k → move (D B x y r) h k (holds f x y r)) (snd p x) (snd q y))
        (holds e x y r))
    where
      p = X₀.realize (fst (first e))
      q = Y₀.realize (fst (second e))

  module U = Inputs M V (left A) (L B) (first f) (first g) using (ids; convert)
  module W = Inputs M V (right A) (R B) (second f) (second g) using (ids; convert)
  ids : FamilyAt A j
  ids = family U.ids W.ids (D paths)
  convert : Value (Π A ids) → Value E
  convert e = together (U.convert (first e)) (W.convert (second e)) (holds e)

  id-funext : Value (Π A ids) → Value (From.Id V C f g)
  id-funext e = From.to-id V C f g (extensionality (convert e))
