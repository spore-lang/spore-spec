{-# OPTIONS --safe --without-K #-}

module Erasure.Partial where

open import Foundation
open import Effects.Tree using (Signature)
open import Effects.Partial

-- An implementation can carry proof or layout state across requests,
-- tail calls and silent steps. The update is arbitrary. No transition
-- deciding what to do next has access to that extra component.
module Ghost {i j k} {S : Signature} {A : Set i} {X : Set j} {G : Set k}
             (code : Machine S A X) (update : X → G → G) where

  decorate : G → Step S A X → Step S A (X × G)
  decorate g (halt a) = halt a
  decorate g (tick y) = tick (y , update y g)
  decorate g (send q f) = send q (λ r → f r , update (f r) g)

  full : Machine S A (X × G)
  full (x , g) = decorate g (code x)

  data Projects : X × G → X → Set (j ⊔ k) where
    forget : ∀ {x g} → Projects (x , g) x

  local : (g : G) (s : Step S A X) → Match _≡_ Projects (decorate g s) s
  local g (halt a) = end refl
  local g (tick y) = silent forget
  local g (send q k) = same-request q λ r → forget

  preserves : ∀ {p x} → Projects p x → Match _≡_ Projects (full p) (code x)
  preserves (forget {x} {g}) = local g (code x)

  module Correct = Simulation full code _≡_ Projects preserves

  experiment : (x : X) (g : G) (test : Probe S) →
               Agrees _≡_ (observe test full (x , g)) (observe test code x)
  experiment x g test = Correct.compatible test forget

  forever : (x : X) (g : G) →
            (Diverges full (x , g) → Diverges code x) ×
            (Diverges code x → Diverges full (x , g))
  forever x g = divergence {m = full} {n = code} {x = x , g} {y = x} _≡_ (experiment x g)
