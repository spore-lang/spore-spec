{-# OPTIONS --safe --without-K #-}

module Views.Polarity where

open import Foundation
open import PathRules using (Rules)
open import Views.Variance using (Sign; positive; negative; flip; Direction; compose;
  Form; hole; closed; pair; either; arrow; list; denote; lift; module Composition)

-- Inspect the signature of each field, property, method and branch at
-- one parameter. The domain of either kind of arrow reverses the sign.
-- An unmarked family supplies no map, even if its implementation happens
-- to ignore its argument. A constrained index is checked the same way.
data Raw : Set₁ where
  parameter : Raw
  literal : Set → Raw
  product sum function : Raw → Raw → Raw
  sequence : Raw → Raw
  unmarked : (Set → Set) → Raw → Raw

data Position : Set where
  fixed : Position
  slot : Sign → Position

reverse : Position → Position
reverse fixed = fixed
reverse (slot s) = slot (flip s)

Allowed : Raw → Position → Set
Allowed parameter (slot positive) = ⊤
Allowed parameter (slot negative) = ⊥
Allowed parameter fixed = ⊥
Allowed (literal _) p = ⊤
Allowed (product X Y) p = Allowed X p × Allowed Y p
Allowed (sum X Y) p = Allowed X p × Allowed Y p
Allowed (function X Y) p = Allowed X (reverse p) × Allowed Y p
Allowed (sequence X) p = Allowed X p
Allowed (unmarked F X) p = Allowed X fixed

private
  variable
    s : Sign
    p q : Position
    X Y : Raw
    A B C : Set

both : Dec A → Dec B → Dec (A × B)
both (yes a) (yes b) = yes (a , b)
both (no n) _ = no (n ∘ fst)
both _ (no n) = no (n ∘ snd)

check : (X : Raw) (p : Position) → Dec (Allowed X p)
check parameter (slot positive) = yes tt
check parameter (slot negative) = no id
check parameter fixed = no id
check (literal A) p = yes tt
check (product X Y) p = both (check X p) (check Y p)
check (sum X Y) p = both (check X p) (check Y p)
check (function X Y) p = both (check X (reverse p)) (check Y p)
check (sequence X) p = check X p
check (unmarked F X) p = check X fixed

meaning : Raw → Set → Set
meaning parameter A = A
meaning (literal K) A = K
meaning (product X Y) A = meaning X A × meaning Y A
meaning (sum X Y) A = meaning X A ⊎ meaning Y A
meaning (function X Y) A = meaning X A → meaning Y A
meaning (sequence X) A = List (meaning X A)
meaning (unmarked F X) A = F (meaning X A)

independent : (X : Raw) → Allowed X fixed → (A B : Set) → meaning X A ≡ meaning X B
independent parameter ()
independent (literal K) _ A B = refl
independent (product X Y) (x , y) A B =
  cong₂ _×_ (independent X x A B) (independent Y y A B)
independent (sum X Y) (x , y) A B =
  cong₂ _⊎_ (independent X x A B) (independent Y y A B)
independent (function X Y) (x , y) A B =
  cong₂ (λ U V → U → V) (independent X x A B) (independent Y y A B)
independent (sequence X) x A B = cong List (independent X x A B)
independent (unmarked F X) x A B = cong F (independent X x A B)

compile : (X : Raw) → Allowed X (slot s) → Form lzero s
compile (literal K) _ = closed K
compile (product X Y) (x , y) = pair (compile X x) (compile Y y)
compile (sum X Y) (x , y) = either (compile X x) (compile Y y)
compile (function X Y) (x , y) = arrow (compile X x) (compile Y y)
compile (sequence X) x = list (compile X x)
compile (unmarked F X) x = closed (F (meaning X ⊤))
compile {positive} parameter _ = hole
compile {negative} parameter ()

sound : (X : Raw) (a : Allowed X (slot s)) (A : Set) →
        denote (compile {s} X a) A ≡ meaning X A
sound {positive} parameter a A = refl
sound {negative} parameter ()
sound (literal K) a A = refl
sound {s} (product X Y) (x , y) A = cong₂ _×_ (sound {s} X x A) (sound {s} Y y A)
sound {s} (sum X Y) (x , y) A = cong₂ _⊎_ (sound {s} X x A) (sound {s} Y y A)
sound {s} (function X Y) (x , y) A =
  cong₂ (λ U V → U → V) (sound {flip s} X x A) (sound {s} Y y A)
sound {s} (sequence X) x A = cong List (sound {s} X x A)
sound (unmarked F X) x A = cong F (independent X x ⊤ A)

-- The only casts below are across the interpretation theorem. The two
-- conversions at an intermediate view cancel by Id induction, without K.
cancel : (e : A ≡ B) (x : A) → cast (sym e) (cast e x) ≡ x
cancel refl x = refl

module Checked (s : Sign) (X : Raw) (a : Allowed X (slot s)) where
  view : Direction s A B → meaning X A → meaning X B
  view {A} {B} f x = cast (sound {s} X a B)
    (lift (compile {s} X a) f (cast (sym (sound {s} X a A)) x))

  coherent : (R : Rules) (f : Direction s A B) (g : Direction s B C) (x : meaning X A) →
             view {B} {C} g (view {A} {B} f x) ≡ view {A} {C} (compose s f g) x
  coherent {A} {B} {C} R f g x =
    let P = compile {s} X a
        y = cast (sym (sound {s} X a A)) x
    in cong (cast (sound {s} X a C))
            (trans (cong (lift P g) (cancel (sound {s} X a B) (lift P f y)))
                   (Composition.lift-compose R P f g y))

double-negative : Allowed (function (function parameter (literal ℕ)) (literal ℕ)) (slot positive)
double-negative = (tt , tt) , tt

reject-mixed : ¬ Allowed (product parameter (function parameter (literal ℕ))) (slot positive)
reject-mixed = fst ∘ snd

opaque-even-under-two-inputs :
  ¬ Allowed (function (function (unmarked List parameter) (literal ℕ)) (literal ℕ)) (slot positive)
opaque-even-under-two-inputs = fst ∘ fst


-- Substitute an already checked, marked family. A fixed slot cannot be
-- turned into a varying slot by specializing an enclosing signature.
plug : Raw → Raw → Raw
plug parameter Z = Z
plug (literal K) Z = literal K
plug (product X Y) Z = product (plug X Z) (plug Y Z)
plug (sum X Y) Z = sum (plug X Z) (plug Y Z)
plug (function X Y) Z = function (plug X Z) (plug Y Z)
plug (sequence X) Z = sequence (plug X Z)
plug (unmarked F X) Z = unmarked F (plug X Z)

infixl 6 _·_
_·_ : Position → Position → Position
fixed · q = fixed
slot positive · q = q
slot negative · q = reverse q

domain : (p q : Position) → (reverse p · q) ≡ reverse (p · q)
domain fixed q = refl
domain (slot positive) q = refl
domain (slot negative) fixed = refl
domain (slot negative) (slot positive) = refl
domain (slot negative) (slot negative) = refl

specialize : (X Y : Raw) (p q : Position) →
             Allowed X p → Allowed Y q → Allowed (plug X Y) (p · q)
specialize parameter Z fixed q ()
specialize parameter Z (slot positive) q a b = b
specialize parameter Z (slot negative) q ()
specialize (literal K) Z p q a b = tt
specialize (product X Y) Z p q (x , y) z =
  specialize X Z p q x z , specialize Y Z p q y z
specialize (sum X Y) Z p q (x , y) z =
  specialize X Z p q x z , specialize Y Z p q y z
specialize (function X Y) Z p q (x , y) z =
  subst (Allowed (plug X Z)) (domain p q) (specialize X Z (reverse p) q x z) ,
  specialize Y Z p q y z
specialize (sequence X) Z p q x z = specialize X Z p q x z
specialize (unmarked F X) Z p q x z = specialize X Z fixed q x z

meaning-plug : (X Y : Raw) (A : Set) → meaning (plug X Y) A ≡ meaning X (meaning Y A)
meaning-plug parameter Z A = refl
meaning-plug (literal K) Z A = refl
meaning-plug (product X Y) Z A = cong₂ _×_ (meaning-plug X Z A) (meaning-plug Y Z A)
meaning-plug (sum X Y) Z A = cong₂ _⊎_ (meaning-plug X Z A) (meaning-plug Y Z A)
meaning-plug (function X Y) Z A =
  cong₂ (λ U V → U → V) (meaning-plug X Z A) (meaning-plug Y Z A)
meaning-plug (sequence X) Z A = cong List (meaning-plug X Z A)
meaning-plug (unmarked F X) Z A = cong F (meaning-plug X Z A)
