{-# OPTIONS --safe --cubical #-}

-- Both side paths have the required endpoints. Their compatibility
-- at the top is a genuine condition on paths, not on endpoints.
module Cubical.Diamond where

open import Foundation
open import Cartesian.Diamond
open import Cubical.Identity using (Path)
open import Cubical.Erasure using (Empty)
open import Cubical.Kernel using (module Bridge)
open import Cubical.Glue using (negation; to-path; distinct-loops)

twist : Bool ≡ Bool
twist = Bridge.path-to-id (to-path negation)

compatible : FillTop twist twist
compatible = same-path twist

incompatible : FillTop refl twist → Empty
incompatible h = distinct-loops
  (subst (λ p → Path (Bridge.id-to-path p) (to-path negation))
         (sym (detect twist h)) (Bridge.round-path (to-path negation)))
