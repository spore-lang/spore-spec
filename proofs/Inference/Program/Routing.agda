{-# OPTIONS --safe --without-K #-}

-- The ordering of fields is part of evaluation, whereas coverage uses
-- a product in declaration order. Prove both views agree on related
-- data. The synthetic product of the remaining columns is not a new
-- source of descent.
open import Inference.Program.Syntax

module Inference.Program.Routing {Name : Set} (D : Language.Program Name) where

open import Foundation
open Language Name
open import Inference.Program.Patterns
import Inference.Program.Fields as F
open import Inference.Program.Match Name using (module Columns)
open import Inference.Program.Rank D
import Evidence.Matrix as M

private
  variable
    a b c u v : Ty
    x y z w : Value
    n : Axes
    i j : Origin
    o : FieldOrder

record Routed {o a b u v x y z w} (s : F.Plan o a b u v)
  (h : Related a x y) (k : Related b z w) (i j : Origin) (n : Axes) : Set where
  constructor routed
  field
    l l′ r r′ : Value
    pick-l : Columns.Picks o x z l r
    pick-r : Columns.Picks o y w l′ r′
    first : Related u l l′
    rest : Related v r r′
    first-bound : Holds (selected o i j) n (mark u l l′)
    rest-bound : Holds (rest-of o i j) n (mark v r r′)
    tests : ∀ d (p : Mask d u) (q : Mask d v) →
      M.matches (columns d s p q) (view d a h , view d b k) ≡
      (M.matches p (view d u first) M.and M.matches q (view d v rest))

private
  commute : ∀ p q → (p M.and q) ≡ (q M.and p)
  commute true true = refl
  commute true false = refl
  commute false false = refl
  commute false true = refl

  exchange : ∀ p q r → (p M.and q M.and r) ≡ (q M.and p M.and r)
  exchange true q r = refl
  exchange false false r = refl
  exchange false true r = refl

route : ∀ {i j n} (s : F.Plan o a b u v) (h : Related a x y) (k : Related b z w) →
  Holds i n (mark a x y) → Holds j n (mark b z w) → Routed s h k i j n
route F.lead h k x y = routed _ _ _ _ Columns.head Columns.head h k x y (λ _ _ _ → refl)
route {a = a} {b = b} F.trail h k x y = routed _ _ _ _ Columns.tail Columns.tail k h y x
  (λ d l r → commute (M.matches r (view d a h)) (M.matches l (view d b k)))
route {a = a} {b = product b c} {u = u} {i = i} {j} {n} (F.enter {v = v} s) h (pair′ f g) x y
  with route {i = project j first-slot} {j = project j second-slot} {n} s f g
    (subterm {j} {n} y proj₁) (subterm {j} {n} y proj₂)
... | routed _ _ _ _ p q l r t e masks = routed _ _ _ _ (Columns.deep p) (Columns.deep q)
    l (pair′ h r) t (x , e) mask-equality
  where
  mask-equality : ∀ d (m : Mask d u) (k : Mask d (product a v)) →
    M.matches (columns d (F.enter {a = a} s) m k) (view d a h , view d (product b c) (pair′ f g)) ≡
    (M.matches m (view d u l) M.and M.matches k (view d (product a v) (pair′ h r)))
  mask-equality zero M.any M.any = refl
  mask-equality (suc d) b M.any rewrite masks (suc d) b M.any = refl
  mask-equality (suc d) b (M.both m k) rewrite masks (suc d) b k =
    exchange (M.matches m (view (suc d) a h)) (M.matches b (view (suc d) u l))
      (M.matches k (view (suc d) v r))
