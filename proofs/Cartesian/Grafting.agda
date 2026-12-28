{-# OPTIONS --safe --without-K #-}

-- Compose the shared control trees before looking at any local
-- marks. Label each resulting leaf by its two source positions.
module Cartesian.Grafting where

open import Foundation
open import Cartesian.Traces using (module Trees)
open import Cartesian.Container using (IsSet)
open import Cartesian.Leaves using (module Control)
open import Cartesian.Guarded using (module Model)
open import Cartesian.ProgramKan using (module Theorem)
open import Cartesian.Sequencing using (module For)
open import Task.Tree using (Signature; Command; Reply)
open import PathRules using (Rules; module Derived)

private
  variable
    i j : Level
    X : Set i
    Y : Set j

module Build (M : Rules) (S : Signature) (s : IsSet (Command S)) where
  open Derived M using (funext)
  open Trees M S s using (Program; module T; module Map)
  open Control M S s using (Tree; TreeOf; Leaf; relabel; module Colour; module Change)
  open Theorem M S s using (returned)
  open Model M S s using (done)
  open For M S s using (now; bind; before; after)

  pure : X → TreeOf X
  pure x = returned , λ _ → x
  read-now : (x : X) → Colour.read X (now x) ≡ pure x
  read-now {X = X} x = Colour.agree X _ _ shape marks
    where
      shape : Colour.shape X (now x) ≡ returned
      shape = T.Equality.ext ⊤ λ { zero → refl ; (suc n) → refl }
      marks : ∀ n → Colour.at-depth X n (Colour.read X (now x)) ≡ Colour.at-depth X n (pure x)
      marks zero = refl
      marks (suc n) = cong ((done , (λ _ → tt)) ,_) (funext λ { (_ , ()) })

  immediate : (x : X) → Colour.write X (pure x) ≡ now x
  immediate {X = X} x = trans (cong (Colour.write X) (sym (read-now x))) (Colour.back-to-program X (now x))

  module PairOf (t : Tree) (d : Leaf t → Tree) where
    Sources = Σ (Leaf t) λ l → Leaf (d l)
    start : Program (Leaf t)
    start = Colour.write _ (t , id)
    next : Leaf t → Program Sources
    next l = Colour.write _ (d l , (l ,_))
    opaque
      record-of : TreeOf Sources
      record-of = Colour.read Sources (bind start next)
    tree = fst record-of
    source : Leaf tree → Sources
    source = snd record-of

    -- Coloured execution is completely determined by an execution
    -- at these small indices. The colours themselves may be higher.
    opaque
      unfolding record-of
      run : (a : Leaf t → X) (f : X → Program Y) (g : Sources → Y) →
        (∀ l → f (a l) ≡ Colour.write Y (d l , λ r → g (l , r))) →
        Colour.write Y (tree , g ∘ source) ≡ bind (Colour.write X (t , a)) f
      run {X = X} {Y = Y} a f g e =
        trans (sym (Change.map-write g record-of)) (trans
          (cong (Map.lift g) (Colour.back-to-program Sources (bind start next)))
          (trans (after start next g) (trans
            (cong (bind start) (funext λ l → trans (Change.map-write g (d l , (l ,_))) (sym (e l))))
            (trans (sym (before start a f))
              (cong (λ z → bind z f) (Change.map-write a (t , id)))))))

  graft : TreeOf X → (X → TreeOf Y) → TreeOf Y
  graft (t , a) f = P.tree , λ l → snd (f (a (fst (P.source l)))) (snd (P.source l))
    where module P = PairOf t (λ l → fst (f (a l)))

  computes : (z : TreeOf X) (f : X → TreeOf Y) →
    Colour.write Y (graft z f) ≡ bind (Colour.write X z) (Colour.write Y ∘ f)
  computes {Y = Y} (t , a) f = PairOf.run t (λ l → fst (f (a l))) a (Colour.write Y ∘ f)
    (λ p → snd (f (a (fst p))) (snd p)) (λ _ → refl)
