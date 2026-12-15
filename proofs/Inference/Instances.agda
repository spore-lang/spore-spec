{-# OPTIONS --safe --without-K #-}

module Inference.Instances where

open import Foundation
open import Inference.Unique using (module Example)
open import Inference.Rows Bool Example.bool?
open Least

-- Track one label with two possible row variables. A second callback
-- can remove an apparent ambiguity regardless of the operand order.
shared : Clause
shared = choose true false (λ ()) []

late early : List Clause
late = shared ∷ force false ∷ []
early = force false ∷ shared ∷ []

later-minimum : Least late (forced late)
later-minimum = minimum (λ { .shared here → inr (inl (there here))
                           ; .(force false) (there here) → there here })
                         (lower late)

earlier-minimum : Least early (forced early)
earlier-minimum = minimum (λ { .(force false) here → here
                             ; .shared (there here) → inr (inl here) })
                           (lower early)

unforced : ¬ forced late true
unforced (there (there ()))

forced-right : ∀ {P} → Least late P → P false × (¬ P true)
forced-right l = meets l (force false) (there here) , λ p →
  unforced (necessary l true p)

no-least : ¬ (Σ Row (Least (shared ∷ [])))
no-least (_ , l) with monotone (necessary l) (meets l) shared here
... | inl (there ())
... | inr (inl (there ()))
... | inr (inr ())
