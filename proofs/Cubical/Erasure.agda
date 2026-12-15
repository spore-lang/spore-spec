{-# OPTIONS --safe --cubical=no-glue #-}

module Cubical.Erasure where

open import Cubical.Identity
open import Cubical.Kernel using (module Bridge)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Unit using (⊤; tt)

private
  variable
    i j k : Level
    A : Set i
    V : Set k
    a b : A

-- Observers map a logical value to its retained representation. They
-- must be defined uniformly on the entire family, including neutral
-- evidence. Observational agreement never enters type conversion.
id-transport : (F : A → Set j) (observe : (x : A) → F x → V)
               (p : Id a b) (v : F a) →
               Id (observe b (transport F p v)) (observe a v)
id-transport F observe refl v = refl

id-eliminate : (C : (x : A) → Id a x → Set j)
               (observe : (x : A) (p : Id a x) → C x p → V)
               (d : C a refl) (p : Id a b) →
               Id (observe b p (id-induction C d p)) (observe a refl d)
id-eliminate C observe d refl = refl

path-transport-agrees : (F : A → Set j) (observe : (x : A) → F x → V)
                        (p : Path a b) (v : F a) →
                        Path (observe b (path-transport F p v)) (observe a v)
path-transport-agrees {a = a} F observe p v =
  path-induction (λ b q → Path (observe b (path-transport F q v)) (observe a v))
                 (map (observe a) (path-transport-refl F v)) p

path-eliminate : (C : (x : A) → Path a x → Set j)
                 (observe : (x : A) (p : Path a x) → C x p → V)
                 (d : C a (constant a)) (p : Path a b) →
                 Path (observe b p (path-induction C d p)) (observe a (constant a) d)
path-eliminate {a = a} C observe d p =
  path-induction
    (λ b q → Path (observe b q (path-induction C d q)) (observe a (constant a) d))
    (map (observe a (constant a)) (path-induction-refl C d)) p

-- A counterexample to reflecting equality of erased representations.
forget : Bool → ⊤
forget _ = tt

same-storage : Id (forget true) (forget false)
same-storage = refl

data Empty : Set where

no-id : Id true false → Empty
no-id ()

no-path : Path true false → Empty
no-path p = no-id (Bridge.path-to-id p)
