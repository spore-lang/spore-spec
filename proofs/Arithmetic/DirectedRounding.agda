{-# OPTIONS --safe --without-K #-}

module Arithmetic.DirectedRounding where

open import Foundation

-- D-float, excluding NaNs. Use lt and next_down for the lower bound,
-- or flip lt and use next_up for the upper bound. Wide includes infinities.
-- The numerical order need not distinguish the two encodings of zero.
module Correction {Wide Narrow : Set}
                  (lt : Wide → Wide → Bool)
                  (widen : Narrow → Wide)
                  (nearest : Wide → Narrow)
                  (step : Narrow → Narrow) where

  infix 4 _<_ _≤_

  _<_ _≤_ : Wide → Wide → Set
  x < y = lt x y ≡ true
  x ≤ y = lt y x ≡ false

  directed : Wide → Narrow
  directed x with lt x (widen (nearest x))
  ... | true = step (nearest x)
  ... | false = nearest x

  Tight : Wide → Narrow → Set
  Tight x y = (widen y ≤ x) × (∀ v → widen v ≤ x → widen v ≤ widen y)

  record Laws : Set where
    field
      weaken : ∀ {x y} → x < y → x ≤ y
      chain : ∀ {x y z} → x ≤ y → y < z → x < z
      monotone : ∀ {x y} → x ≤ y → widen (nearest x) ≤ widen (nearest y)
      exact : ∀ v → widen (nearest (widen v)) ≡ widen v
      -- At the bottom endpoint no step is required.
      progress : ∀ {x} y → x < widen y → widen (step y) < widen y
      adjacent : ∀ y v → widen v < widen y → widen v ≤ widen (step y)

  module Proof (laws : Laws) where
    open Laws laws

    -- A representable value strictly below the candidate cannot exceed x.
    below : ∀ {x} v → widen v < widen (nearest x) → widen v ≤ x
    below {x} v before with lt x (widen v) in cmp
    ... | false = refl
    ... | true = abort (impossible (trans (sym before) bound))
      where
      bound : widen (nearest x) ≤ widen v
      bound = subst (widen (nearest x) ≤_) (exact v) (monotone (weaken cmp))

      impossible : true ≡ false → ⊥
      impossible ()

    tight : ∀ x → Tight x (directed x)
    tight x with lt x (widen (nearest x)) in cmp
    ... | false = cmp , λ v p → subst (_≤ widen (nearest x)) (exact v) (monotone p)
    ... | true = below (step (nearest x)) (progress (nearest x) cmp) ,
                 λ v p → adjacent (nearest x) v (chain p cmp)
