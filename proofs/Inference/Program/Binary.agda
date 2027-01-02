{-# OPTIONS --safe --without-K #-}

-- A finite observation of a Boolean-indexed W. The two children
-- occupy distinct closure slots, even when their values coincide.
open import Inference.Program.Syntax

module Inference.Program.Binary {Name : Set} (D : Language.Program Name) where

open import Foundation
open Language Name
open import Inference.Program.Machine D
open import Inference.Program.Relation D

pattern children l r = closure
  (match (var 0) (arm (test true) done (var 1) (arm (test false) done (var 2) end)))
  (l ∷ r ∷ [])
pattern fork l r = wrap right (children l r)

node : Value → Value → Value
node l r = fork l r

private
  variable
    a : Ty
    l r l′ r′ : Value

  choose-left : Runs (apply (children l r) (flag true)) l
  choose-left k h = move refl (move refl (move refl (move refl (move refl (move refl (move refl h))))))

  choose-right : Runs (apply (children l r) (flag false)) r
  choose-right k h = move refl (move refl (move refl (move refl (move refl (move refl (move refl (move refl h)))))))

-- The arrow case quantifies over every related pair of inputs.
-- Case analysis on that evidence avoids any function extensionality.
paired : Related (tree a bool) l l′ → Related (tree a bool) r r′ →
  Related (tree a bool) (fork l r) (fork l′ r′)
paired {l = l} {l′} {r} {r′} x y = split′ λ where
  (scalar true) → yield l l′ choose-left choose-left x
  (scalar false) → yield r r′ choose-right choose-right y
