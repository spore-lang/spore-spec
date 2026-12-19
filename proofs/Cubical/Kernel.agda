{-# OPTIONS --safe --cubical=no-glue #-}

module Cubical.Kernel where

open import Cubical.Identity
open import PathRules using (Rules; module Derived)
import Cubical.Kan

-- A concrete interpretation of every operation used by the typed syntax.
-- The reflexivity clauses for induction and transport inhabit paths.
model : Rules
model = record
  { Path = Path
  ; constant = constant
  ; induction = path-induction
  ; induction-refl = path-induction-refl
  ; transport = path-transport
  ; transport-refl = path-transport-refl
  ; function = Functions.function-path
  }

module Bridge = Derived model


private
  variable
    i j : Level
    A : Set i
    a b : A

bridge-transport : (p : Id a b) →
                   Id (Bridge.id-to-path p) (transport (Path a) p (constant a))
bridge-transport refl = refl

reverse-unfolds : (p : Path a b) →
                  Id (Bridge.path-to-id p) (path-transport (Id a) p refl)
reverse-unfolds p = refl

unfolds : {B : A → Set j} {f g : (x : A) → B x} (h : (x : A) → Id (f x) (g x)) →
          Id (Bridge.funext {B = B} {f} {g} h)
             (Bridge.path-to-id (λ r x → Bridge.id-to-path (h x) r))
unfolds h = refl
