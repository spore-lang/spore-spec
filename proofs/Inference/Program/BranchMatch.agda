{-# OPTIONS --safe --without-K #-}

-- An optional return is the ordinary sum of unit and the payload.
-- A row choice comes with the actual source machine steps. They work
-- even if the encoding of a payload is neutral or contains a closure.
module Inference.Program.BranchMatch where

open import Foundation
open import Inference.Program.Syntax
import Inference.Program.Machine as Machine

private
  variable
    ℓ : Level
    X : Set ℓ

extend : List X → Choice X → List X
extend ys miss = ys
extend ys (hit x) = ys ++ (x ∷ [])

pick : Bool → X → X → X
pick true x _ = x
pick false _ y = y

module Steps {Name : Set} (D : Language.Program Name) {ℓ} {X : Set ℓ}
    (encode : X → Language.Value Name) where
  open Language Name
  open Machine D

  -- The source environment is newest first. Slot numbers in a
  -- return block grow from the oldest binder to the newest.
  stash : List X → Env → Env
  stash [] γ = γ
  stash (x ∷ xs) γ = stash xs (encode x ∷ γ)

  private
    snoc : ∀ ys x γ → stash (ys ++ (x ∷ [])) γ ≡ encode x ∷ stash ys γ
    snoc [] _ _ = refl
    snoc (z ∷ ys) x γ = snoc ys x (encode z ∷ γ)

    pack-sum : Choice X → Value
    pack-sum miss = wrap left one
    pack-sum (hit x) = wrap right (encode x)

    rows : Bool → Term → Term → Rows
    rows true t u = arm (tag right bind) done t (arm (tag left omitted) done u end)
    rows false t u = arm (tag left omitted) done t (arm (tag right bind) done u end)

  Leads : Bool → Choice X → Bool → Set ℓ
  Leads p y i = ∀ t u ys γ k →
    (return (pack-sum y) ▷ cases (rows p t u) (stash ys γ) ∷ k) ↝
    (run (pick i t u) (stash (extend ys y) γ) ▷ k)

  some-first : ∀ x → Leads true (hit x) true
  some-first x t u ys γ k rewrite snoc ys x γ = move refl (move refl (move refl stop))

  some-next : ∀ x → Leads false (hit x) false
  some-next x t u ys γ k rewrite snoc ys x γ = move refl (move refl (move refl (move refl stop)))

  none-first : Leads false miss true
  none-first t u ys γ k = move refl (move refl (move refl stop))

  none-next : Leads true miss false
  none-next t u ys γ k = move refl (move refl (move refl (move refl stop)))

-- The evaluator uses the very row certified here. No agreement
-- between two external tests of a constructor is assumed.
record Decision {ℓ} {X : Set ℓ} (p : Bool) (y : Choice X) : Set (lsuc lzero ⊔ ℓ) where
  constructor via
  field
    first-row : Bool
    reduces : ∀ {Name : Set} (D : Language.Program Name) (encode : X → Language.Value Name) →
      Steps.Leads D encode p y first-row

decide : ∀ p (y : Choice X) → Decision p y
decide true (hit x) = via true (λ D e → Steps.some-first D e x)
decide false (hit x) = via false (λ D e → Steps.some-next D e x)
decide false miss = via true (λ D e → Steps.none-first D e)
decide true miss = via false (λ D e → Steps.none-next D e)
