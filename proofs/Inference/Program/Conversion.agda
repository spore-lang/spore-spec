{-# OPTIONS --safe --without-K #-}

-- Use the existing conversion relation. A delta equation exposes
-- exactly one transition. Only a final data value emits a rigid tree.
open import Inference.Program.Syntax

module Inference.Program.Conversion {Name : Set} (D : Language.Program Name) where

open import Foundation
open Language Name
open import Inference.Program.Machine D
open import Inference.Program.Readback Name
import Inference.Program.Substitution as Sub
import Inference.Unfolding as U
import Inference.HeadComparison as H

private
  variable
    s t : State
    v w : Value
    a b : Code

  final : State → Choice Code
  final (return v ▷ []) = read v
  final _ = miss

  -- A blocked test has no data observation. Its equation is reflexive,
  -- so no finite derivation can unfold it into a rigid mismatch.
  equation : State → Choice State → Choice Code → U.Body State
  equation _ (hit t) _ = U.call t
  equation _ miss (hit a) = U.embed a
  equation s miss miss = U.call s

unfold : State → U.Body State
unfold s = equation s (step s) (final s)

module Def = U.Definitions unfold
module Compare = H.Check unfold (λ _ → 0)
open Def using (_⇓_; Converts; delta; quoted)

data Observes (s : State) (a : Code) : Set where
  result′ : ∀ {v} → s ↝ (return v ▷ []) → read v ≡ hit a → Observes s a

forward : Observes s a → U.call s ⇓ a
forward (result′ stop p) = delta (subst (_⇓ _) (sym (cong (equation _ miss) p)) (quoted _))
forward (result′ (move {s} p k) q) =
  delta (subst (_⇓ _) (sym (cong (λ u → equation s u (final s)) p)) (forward (result′ k q)))

private
  at-end : final s ≡ hit a → Observes s a
  at-end {return v ▷ []} p = result′ stop p
  at-end {return v ▷ _ ∷ _} ()
  at-end {run _ _ ▷ _} ()
  at-end {select _ ▷ _} ()
  at-end {guards _ _ _ _ ▷ _} ()
  at-end {apply _ _ ▷ _} ()

backward : U.call s ⇓ a → Observes s a
backward {s} (delta e) with step s in p | final s in q
... | miss | hit b = subst (Observes s) (Def.unique (quoted b) e) (at-end q)
... | miss | miss = backward e
... | hit t | _ with backward e
...   | result′ k r = result′ (move p k) r

-- Equality of first-order outputs is both sufficient and necessary.
-- A caller with data endpoints can also decide conversion with the
-- certified head/descent budget from the existing comparison proof.
module Endpoints (p : s ↝ (return v ▷ [])) (q : t ↝ (return w ▷ []))
    (l : read v ≡ hit a) (r : read w ≡ hit b) where
  lhs = forward (result′ p l)
  rhs = forward (result′ q r)

  module Bound = Compare.Bound lhs rhs

  decide : Dec (Converts (U.call s) (U.call t))
  decide = Bound.decide

  reflects : Converts (U.call s) (U.call t) → v ≡ w
  reflects e = faithful {v} {w} l r (Def.reflects lhs rhs e)

  agrees : v ≡ w → Converts (U.call s) (U.call t)
  agrees e = Def.common lhs rhs (inj (trans (sym l) (trans (cong read e) r)))

-- Once one side of a conversion produces data, transport recovers
-- the other run. Substitution may identify previously distinct slots,
-- so this theorem deliberately transports only positive conversions.
preserve : ∀ σ → (∀ i → Data (σ i)) → Observes s a → Converts (U.call s) (U.call t) →
  Converts (U.call (Sub.act D σ s)) (U.call (Sub.act D σ t))
preserve σ h obs@(result′ {v} p l) e with backward (fst (Def.transports e) (forward obs))
... | result′ {w} q r with faithful {v} {w} l r refl
...   | refl with substitute σ h v (_ , l)
...     | _ , k = Def.common (forward (result′ (Sub.steps D σ p) k))
                             (forward (result′ (Sub.steps D σ q) k)) refl
