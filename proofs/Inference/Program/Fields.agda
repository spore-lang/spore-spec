{-# OPTIONS --safe --without-K #-}

-- A record payload is a right-associated product in declaration order.
-- One step selects any remaining column, leaving all other columns in
-- their original relative order. Repeating the step gives test order.
module Inference.Program.Fields where

open import Foundation
open import Inference.Program.Syntax

private
  variable
    a b c u v : Ty
    o : FieldOrder

data Plan : FieldOrder → Ty → Ty → Ty → Ty → Set where
  lead : Plan direct-order a b a b
  trail : Plan reverse-order a b b a
  enter : Plan o b c u v → Plan (further o) a (product b c) u (product a v)

plan : ∀ o a b → Choice (Σ Ty λ u → Σ Ty λ v → Plan o a b u v)
plan direct-order a b = hit (_ , _ , lead)
plan reverse-order a b = hit (_ , _ , trail)
plan (further o) a (product b c) =
  then-match (plan o b c) λ { (_ , _ , h) → hit (_ , _ , enter h) }
plan _ _ _ = miss

-- Every selected position has a plan. The residual telescope is the
-- prefix followed by the suffix, with no sorting or equality test on
-- types. Repeating the construction can select an arbitrary ordering.
module Positions where
  data Select (o : FieldOrder) : Ty → Ty → Ty → Set where
    via : Plan o a b u v → Select o (product a b) u v

  private
    lift : Select o b u v → Select (further o) (product a b) u (product a v)
    lift (via p) = via (enter p)

  layout : List Ty → Ty
  layout [] = unit
  layout (x ∷ []) = x
  layout (x ∷ y ∷ ys) = product x (layout (y ∷ ys))

  private
    prefix : ∀ a xs y ys → layout (a ∷ (xs ++ (y ∷ ys))) ≡ product a (layout (xs ++ (y ∷ ys)))
    prefix a [] y ys = refl
    prefix a (x ∷ xs) y ys = refl

  -- Both cases have a nonempty remainder. With one column there is no
  -- pair to take apart and the final pattern is used directly.
  interior : ∀ xs x y ys → Select (column (length xs) (suc (length ys)))
    (layout (xs ++ (x ∷ y ∷ ys))) x (layout (xs ++ (y ∷ ys)))
  interior [] x y ys = via lead
  interior (a ∷ xs) x y ys rewrite prefix a xs x (y ∷ ys) | prefix a xs y ys =
    lift (interior xs x y ys)

  final : ∀ a xs x → Select (column (suc (length xs)) zero)
    (layout (a ∷ (xs ++ (x ∷ [])))) x (layout (a ∷ xs))
  final a [] x = via trail
  final a (b ∷ xs) x = lift (final b xs x)

planned : (s : Plan o a b u v) → plan o a b ≡ hit (u , v , s)
planned lead = refl
planned trail = refl
planned (enter p) rewrite planned p = refl

module Values (Name : Set) where
  open Language Name
  private
    variable
      x y z l r : Value

  -- A common witness for the operational test and reconstruction.
  data Picks : FieldOrder → Value → Value → Value → Value → Set where
    head : Picks direct-order x y x y
    tail : Picks reverse-order x y y x
    deep : Picks o y z l r → Picks (further o) x (pack tuple y z) l (pack tuple x r)

  pick : ∀ o x y → Choice (Σ Value λ l → Σ Value λ r → Picks o x y l r)
  pick direct-order x y = hit (_ , _ , head)
  pick reverse-order x y = hit (_ , _ , tail)
  pick (further o) x (pack tuple y z) =
    then-match (pick o y z) λ { (_ , _ , h) → hit (_ , _ , deep h) }
  pick _ _ _ = miss

  picked : (p : Picks o x y l r) → pick o x y ≡ hit (l , r , p)
  picked head = refl
  picked tail = refl
  picked (deep p) rewrite picked p = refl

  restore : FieldOrder → Value → Value → Choice (Value × Value)
  restore direct-order x y = hit (x , y)
  restore reverse-order x y = hit (y , x)
  restore (further o) l (pack tuple x r) =
    then-match (restore o l r) λ { (y , z) → hit (x , pack tuple y z) }
  restore _ _ _ = miss

  restored : Picks o x y l r → restore o l r ≡ hit (x , y)
  restored head = refl
  restored tail = refl
  restored (deep p) rewrite restored p = refl
