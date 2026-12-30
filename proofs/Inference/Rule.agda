{-# OPTIONS --safe --without-K #-}

-- A dependent sequence of checks. Each step may consult the result
-- of the preceding derivation. Failure of a later step excludes every
-- earlier derivation by coherence, not just the one found by search.
module Inference.Rule where

open import Foundation
open import Evidence.Decision using (Subsingleton; Choice; hit; miss; Witness; unique; extract)
open import Cartesian.Decision using (Decide; decided)

record Rule (X : Set) : Set₁ where
  constructor rule
  field
    Valid : Set
    coherent : Subsingleton Valid
    check : Dec Valid
    result : Valid → X
open Rule public

private
  variable
    X Y : Set

pure : X → Rule X
pure x = rule ⊤ (λ _ _ → refl) (yes tt) (λ _ → x)

known : Choice X → Rule X
known u = rule (Witness u) (unique u) (test u) (extract u)
  where
    test : ∀ {X : Set} (z : Choice X) → Dec (Witness z)
    test (hit _) = yes tt
    test miss = no id

found : (u : Choice X) → Rule (Σ X λ x → u ≡ hit x)
found u = rule (Witness u) (unique u) (check (known u)) (pair u)
  where
    pair : ∀ {X : Set} (v : Choice X) → Witness v → Σ X λ x → v ≡ hit x
    pair (hit x) _ = x , refl

equal : (d : Decide X) (x y : X) → Rule (x ≡ y)
equal d x y = rule _ (decided d) (d x y) id

infixr 1 _>>=_
_>>=_ : Rule X → (X → Rule Y) → Rule Y
r >>= f = rule D one test (λ { (a , b) → result (f (result r a)) b })
  where
    S = f ∘ result r
    D = Σ (Valid r) (Valid ∘ S)

    one : Subsingleton D
    one (a , b) (c , d) with coherent r a c
    ... | refl = cong (a ,_) (coherent (S a) b d)

    test : Dec D
    test with check r
    ... | no bad = no (bad ∘ fst)
    ... | yes a with check (S a)
    ...   | yes b = yes (a , b)
    ...   | no bad = no λ { (c , d) → bad (subst (Valid ∘ S) (coherent r c a) d) }
