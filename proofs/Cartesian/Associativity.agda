{-# OPTIONS --safe --without-K #-}

-- A comparison for every pair, even normalized on identities, does
-- not give the next coherence. Keep the underlying displayed family,
-- pure filling and parameter transport literally unchanged.
module Cartesian.Associativity where

open import Foundation
open import Cartesian.Faces using (Dim; end; var)
open import Cartesian.Uniform
open import Cartesian.Transition
open import Cartesian.Reversible using (module LawsOver)
open import Cartesian.Dependent using (push; Fib)
open import Cartesian.Guarded using (cut)
open import Cartesian.Collision using (domain; values)
open import PathRules using (Rules)

data Axis : Set where
  a b c : Axis

zero-at : Axis → Phase Axis
zero-at i = change (λ _ → var i) at-zero

P = zero-at a
A = line domain P
L = laws domain P
B = family (values Bool) P
module O = LawsOver L

-- In this family both old arguments restrict to tt. Both tokens
-- restrict to the type Bool. The following are genuine instances of
-- all the ordinary data, for every dimension substitution.
module Fill (R : Rules) where
  open Pure R P (values Bool) public using (K; stable)
  module Again {Y} (δ : Axis → Dim Y) = PullPure R P (values Bool) δ

old = displayed (values Bool) P
second = state (zero-at b)
third = state (zero-at c)

-- Insert a loop only on pairs which change the first flag and
-- then the second, before the third flag has been activated.
mark : World Axis → World Axis → World Axis → Bool
mark w v z with state P w | state P v | second v | second z | third z
... | false | true | false | true | false = true
... | _     | _    | _     | _    | _     = false

left-id : ∀ w z → mark w w z ≡ false
left-id w z with state P w
... | false = refl
... | true = refl

right-id : ∀ w v → mark w v v ≡ false
right-id w v with state P w | state P v | second v
... | false | true | false = refl
... | false | true | true = refl
... | false | false | _ = refl
... | true | _ | _ = refl

module Twist (p : Bool ≡ Bool) where
  insert : ∀ {u v w} (r : u ≤ v) (s : v ≤ w) {x y z}
            (h : act domain r x ≡ y) (k : act domain s y ≡ z)
            (t : Out (values Bool) u x) → Bool →
            let out = route (values Bool) s k (route (values Bool) r h t)
            in out ≡ out
  insert _ _ _ _ _ false = refl
  insert {false} {false} {false} _ _ refl refl _ true = refl
  insert {false} {false} {true} _ _ refl refl _ true = refl
  insert {false} {true} {true} _ _ {false} refl refl _ true = p
  insert {false} {true} {true} _ _ {true} refl refl _ true = p
  insert {true} {true} {true} _ _ refl refl _ true = refl

  chosen : O.Displayed B
  O.identity chosen = O.identity old
  O.composition chosen {w} {v} {z} f g {i} {j} {l} e d {x} {y} {a′} h k t =
    trans (insert {state P w} {state P v} {state P z} (advance P f) (advance P g) {x} {y} {a′} h k t (mark w v z))
          (O.composition old f g {i} {j} {l} e d {x} {y} {a′} h k t)

  -- Three actual Cartesian restrictions, each specializing one name.
  W : Dim Axis → Dim Axis → Dim Axis → World Axis
  W x y z = world Axis λ where
    a → x
    b → y
    c → z
  start-cube = W (var a) (var b) (var c)
  first = W (end false) (var b) (var c)
  next = W (end false) (end false) (var c)
  last = W (end false) (end false) (end false)

  f : start-cube ⇒ first
  ren f a = end false
  ren f b = var b
  ren f c = var c
  base f a = refl
  base f b = refl
  base f c = refl

  g : first ⇒ next
  ren g a = var a
  ren g b = end false
  ren g c = var c
  base g a = refl
  base g b = refl
  base g c = refl

  h : next ⇒ last
  ren h a = var a
  ren h b = var b
  ren h c = end false
  base h a = refl
  base h b = refl
  base h c = refl

  -- Here both composites of the action and all argument corrections
  -- coincide definitionally. Thus no associator transport is missing.
  left right : O.Displayed B → Bool ≡ Bool
  left law = trans
    (cong (push B h {end false} refl {tt} refl)
      (O.composition law f g {end false} refl refl {false} refl refl cut))
    (O.composition law (chain f g) h {end false} refl refl {false} refl refl cut)
  right law = trans
    (O.composition law g h {end false} refl refl {tt} refl refl Bool)
    (O.composition law f (chain g h) {end false} refl refl {false} refl refl cut)

  works : left old ≡ right old
  works = refl

  obstruction : left chosen ≡ right chosen → refl ≡ p
  obstruction eq = trans (sym eq) (simplify p)
    where
      simplify : ∀ {X Y : Set} (q : X ≡ Y) → trans (cong id (trans q refl)) refl ≡ q
      simplify refl = refl
