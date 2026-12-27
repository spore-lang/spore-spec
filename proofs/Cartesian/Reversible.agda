{-# OPTIONS --safe --without-K #-}

-- A second presentation of Products for families with higher
-- equality in a single cube. Only this presentation, not the general
-- filling construction, uses the equivalences on the domain.
module Cartesian.Reversible where

open import Foundation
open import Cartesian.Faces using (act-dim)
open import Cartesian.Uniform
open import Cartesian.Dependent using (Family; Arrow; Fib; push)
open import Cartesian.Kripke using (Product; run; runs)
open import Cartesian.Guarded using (module Model)
open import Cartesian.RuntimeArrow using (module Runtime)
open import Cartesian.Container using (IsSet)
open import PathRules using (Rules; module Derived)
open import Task.Tree using (Signature; Command)

record Equivalence {i} {U V : Set i} (f : U → V) : Set i where
  Fibre : V → Set i
  Fibre y = Σ _ λ x → f x ≡ y
  field
    inverse : ∀ y → Fibre y
    contract : ∀ y z → z ≡ inverse y
open Equivalence public

Reversible : ∀ {X i} → Line X i → Set _
Reversible A = ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u) → Equivalence (res A f {t} e)

module LawsOver {X i} {A : Line X i} (l : Laws A) where
  combine : ∀ {w v z} (f : w ⇒ v) (g : v ⇒ z) {t u h}
            (e : act-dim (ren f) t ≡ u) (d : act-dim (ren g) u ≡ h)
            {x y k} → res A f {t} e x ≡ y → res A g {u} d y ≡ k →
            res A (chain f g) (join-coord f g {t} e d) x ≡ k
  combine f g {t} {u} e d {x} p q = trans (sym (comp l f g {t} {u} e d x)) (trans (cong (res A g {u} d) p) q)

  record Displayed {j} (B : Family A j) : Set (lsuc lzero ⊔ i ⊔ j) where
    field
      identity : ∀ w t x (a : Fib B w t x) →
                 push B (keep w) (id-dim t) (unit l w t x) a ≡ a
      composition : ∀ {w v z} (f : w ⇒ v) (g : v ⇒ z) {t u h}
                    (e : act-dim (ren f) t ≡ u) (d : act-dim (ren g) u ≡ h)
                    {x y k} (p : res A f {t} e x ≡ y) (q : res A g {u} d y ≡ k) a →
                    push B g d q (push B f e p a) ≡
                    push B (chain f g) (join-coord f g {t} e d) (combine f g {t} {u} e d p q) a
  open Displayed public

  module Local (R : Rules) (iso : Reversible A) {j} {B : Family A j} (law : Displayed B) where
    open Derived R using (funext)

    functions : Line X (i ⊔ j)
    El functions = Arrow B
    res functions f {t} e a y = let x , p = inverse (iso f {t} e) y in push B f e p (a x)

    apply-at : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u)
               (a : Arrow B w t) {x y} (p : res A f {t} e x ≡ y) →
               push B f e p (a x) ≡ res functions f e a y
    apply-at f {t} e a {x} {y} p = cong (λ z → push B f e (snd z) (a (fst z))) (contract (iso f {t} e) y (x , p))

    structure : Laws functions
    unit structure w t a = funext λ x →
      trans (sym (apply-at (keep w) (id-dim t) a (unit l w t x))) (identity law w t x (a x))
    comp structure f g {t} {u} e d a = funext λ z →
      let y , q = inverse (iso g {u} d) z
          x , p = inverse (iso f {t} e) y
      in trans (composition law f g {t} {u} e d p q (a x))
        (apply-at (chain f g) (join-coord f g {t} e d) a (combine f g {t} {u} e d p q))

    represent : Product B (i ⊔ j)
    Product.obj represent = functions
    Product.laws represent = structure
    Product.call represent _ _ = id
    Product.commutes represent = apply-at
    Product.abstract-op represent = run
    Product.beta represent g f {t} e y = runs g f {t} e (snd (inverse (iso f {t} e) y))
    Product.separate represent {w} {t} {a} {b} e =
      trans (sym (unit structure w t a)) (trans (funext (e (keep w) (id-dim t))) (unit structure w t b))

  module Guarded (R : Rules) (S : Signature) (commands : IsSet (Command S))
                 {j} {B : Family A j} (law : Displayed B) where
    open Model R S commands using (done; delay; request)
    open Derived R using (funext)
    open Runtime R S commands B
    fields : ∀ n s → Displayed (branch n s)
    finite : ∀ n → Displayed (stage n)
    identity (finite zero) _ _ _ _ = refl
    composition (finite zero) _ _ _ _ _ _ _ = refl
    identity (finite (suc n)) w t x (h , k) =
      cong (h ,_) (funext λ p → identity (fields n h) w t x (k p))
    composition (finite (suc n)) f g {t} {u} e d p q (h , k) =
      cong (h ,_) (funext λ r → composition (fields n h) f g {t} {u} e d p q (k r))
    fields n done = law
    fields n delay = finite n
    fields n (request _) = finite n

    full : Displayed computation
    identity full w t x a = Equality.ext λ n → identity (finite n) w t x (observe a n)
    composition full f g {t} {u} e d p q a = Equality.ext λ n → composition (finite n) f g {t} {u} e d p q (observe a n)

    module ProductAt (iso : Reversible A) = Local R iso full
