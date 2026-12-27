{-# OPTIONS --safe --without-K #-}

-- One request, then a return which can depend on the reply.
-- A command with no possible replies still defines a computation.
module Cartesian.Command where

open import Foundation
open import Cartesian.Container using (IsSet)
open import Cartesian.Traces using (module Trees)
open import Cartesian.Leaves using (module Control)
open import Cartesian.Sequencing using (module For)
open import Task.Tree using (Signature; Command; Reply)
open import PathRules using (Rules; module Derived)

module Once (M : Rules) (S : Signature) (s : IsSet (Command S)) where
  open Derived M using (funext)
  open Control M S s using (Tree; TreeOf; Leaf; module Colour)
  open For M S s using (now) renaming (ask to send)
  open Trees M S s using (module T)

  ask : Command S → Tree
  ask c = send c (λ _ → now tt)

  include : ∀ c → Reply S c → Leaf (ask c)
  include c r = suc zero , r , tt , tt
  reply : ∀ c → Leaf (ask c) → Reply S c
  reply c l = fst (snd l)

  module Labels {i} (X : Set i) (c : Command S) (k : Reply S c → X) where
    labelled : TreeOf X
    labelled = ask c , k ∘ reply c
    action = send c (now ∘ k)
    private
      module C = Colour X
      shape : C.shape action ≡ ask c
      shape = T.Equality.ext ⊤ λ { zero → refl ; (suc zero) → refl ; (suc (suc n)) → refl }
      at : ∀ n → C.at-depth n (C.read action) ≡ C.at-depth n labelled
      at zero = cong (T.observe (ask c) 1 ,_) (funext λ { (_ , ()) })
      at (suc zero) = refl
      at (suc (suc n)) = cong (T.observe (ask c) (suc (suc (suc n))) ,_)
        (funext λ { (_ , _ , ()) })
    computes : C.write labelled ≡ action
    computes = trans (cong C.write (sym (C.agree _ _ shape at))) (C.back-to-program action)
