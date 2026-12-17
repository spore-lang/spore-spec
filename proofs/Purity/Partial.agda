{-# OPTIONS --safe --without-K #-}

module Purity.Partial where

open import Foundation
open import Task.Tree using (Signature; Command; Reply; ∅; Tree; done; ask)

private
  variable
    i j k ℓ r : Level
    A : Set i
    B : Set j
    X : Set k
    Y : Set ℓ
    S : Signature

-- Unlike a pure terminating term or well-founded Task tree, a runtime
-- machine may diverge internally via silent tick transitions.
data Step (S : Signature) (A : Set i) (X : Set k) : Set (i ⊔ k) where
  halt : A → Step S A X
  tick : X → Step S A X
  send : (q : Command S) → (Reply S q → X) → Step S A X

Machine : Signature → Set i → Set k → Set (i ⊔ k)
Machine S A X = X → Step S A X

module Termination {i k} {S : Signature} {A : Set i} {X : Set k} (m : Machine S A X) where
  data Certificate (x : X) : Set (i ⊔ k) where
    returns : (a : A) → m x ≡ halt a → Certificate x
    reduces : (y : X) → m x ≡ tick y → Certificate y → Certificate x
    interacts : (q : Command S) (k : Reply S q → X) → m x ≡ send q k →
                (∀ r → Certificate (k r)) → Certificate x

  interpret : ∀ {x} → Certificate x → Tree S A
  interpret (returns a eq) = done a
  interpret (reduces y eq p) = interpret p
  interpret (interacts q k eq p) = ask q (λ r → interpret (p r))

  -- A silent self-edge has no termination certificate and therefore
  -- belongs strictly to the Runtime purity world.
  self-edge : {x : X} → m x ≡ tick x → ¬ Certificate x
  self-edge edge (returns a eq) with trans (sym edge) eq
  ... | ()
  self-edge edge (interacts q k eq p) with trans (sym edge) eq
  ... | ()
  self-edge edge (reduces y eq p) with trans (sym edge) eq
  ... | refl = self-edge edge p

-- Each transition is simulated in lockstep. Under a request the other
-- computation can be stopped or supplied the exact same dependent reply.
data Match {i j k ℓ r} {S : Signature} {A : Set i} {B : Set j} {X : Set k} {Y : Set ℓ}
           (V : A → B → Set r) (R : X → Y → Set (k ⊔ ℓ)) :
           Step S A X → Step S B Y → Set (i ⊔ j ⊔ k ⊔ ℓ ⊔ r) where
  end : ∀ {a b} → V a b → Match V R (halt a) (halt b)
  silent : ∀ {x y} → R x y → Match V R (tick x) (tick y)
  same-request : (q : Command S) {f : Reply S q → X} {g : Reply S q → Y} →
                 (∀ u → R (f u) (g u)) → Match V R (send q f) (send q g)

-- A finite experiment can stop at any node. Its continuation sees the
-- complete reply family, including families with no possible reply.
data Probe (S : Signature) : Set where
  stop : Probe S
  more : Probe S → ((q : Command S) → (Reply S q → Probe S) × (Reply S q ⊎ ⊤)) → Probe S

data Observation (S : Signature) (A : Set i) : Set i where
  cut : Observation S A
  result : A → Observation S A
  delay : Observation S A → Observation S A
  event : Command S → Observation S A → Observation S A

observe : Probe S → Machine S A X → X → Observation S A
observe stop m x = cut
observe (more wait test) m x with m x
... | halt a = result a
... | tick y = delay (observe wait m y)
... | send q k with snd (test q)
...   | inl u = event q (observe (fst (test q) u) m (k u))
...   | inr _ = event q cut

data Agrees {i j r} {S : Signature} {A : Set i} {B : Set j}
            (V : A → B → Set r) :
            Observation S A → Observation S B → Set (i ⊔ j ⊔ r) where
  both-cut : Agrees V cut cut
  both-return : ∀ {a b} → V a b → Agrees V (result a) (result b)
  both-delay : ∀ {x y} → Agrees V x y → Agrees V (delay x) (delay y)
  both-send : ∀ {x y} (q : Command S) → Agrees V x y → Agrees V (event q x) (event q y)

module Simulation {i j k ℓ r} {S : Signature} {A : Set i} {B : Set j} {X : Set k} {Y : Set ℓ}
                  (m : Machine S A X) (n : Machine S B Y)
                  (V : A → B → Set r) (R : X → Y → Set (k ⊔ ℓ))
                  (preserve : ∀ {x y} → R x y → Match V R (m x) (n y)) where

  compatible : ∀ {x y} → (test : Probe S) → R x y →
               Agrees V (observe test m x) (observe test n y)
  compatible stop p = both-cut
  compatible {x} {y} (more wait test) p with m x | n y | preserve p
  ... | halt a | halt b | end v = both-return v
  ... | tick u | tick v | silent r = both-delay (compatible wait r)
  ... | send q f | send .q g | same-request .q h with snd (test q)
  ...   | inl u = both-send q (compatible (fst (test q) u) (h u))
  ...   | inr _ = both-send q both-cut

-- Observing every finite delay distinguishes silent divergence from a
-- value or an external event. The definition needs no host premise.
silent-probe : (n : ℕ) → Probe S
silent-probe zero = stop
silent-probe (suc n) = more (silent-probe n) λ _ → (λ _ → stop) , inr tt

delays : (n : ℕ) → Observation S A
delays zero = cut
delays (suc n) = delay (delays n)

Diverges : Machine S A X → X → Set _
Diverges m x = (n : ℕ) → observe (silent-probe n) m x ≡ delays n

-- Absence of external I/O requests does not imply termination:
-- a Runtime function can diverge silently even with empty signature ∅.
again : Machine ∅ ℕ ⊤
again tt = tick tt

hidden-cycle : Diverges again tt
hidden-cycle zero = refl
hidden-cycle (suc n) = cong delay (hidden-cycle n)

no-certificate : ¬ Termination.Certificate again tt
no-certificate = Termination.self-edge again refl

-- Lockstep preservation reflects as well as preserves divergence.
delay-right : {V : A → B → Set r} {x : Observation S A} {y : Observation S B} →
              (n : ℕ) → Agrees V x y → x ≡ delays n → y ≡ delays n
delay-right zero both-cut refl = refl
delay-right (suc n) (both-delay p) refl = cong delay (delay-right n p refl)

delay-left : {V : A → B → Set r} {x : Observation S A} {y : Observation S B} →
             (n : ℕ) → Agrees V x y → y ≡ delays n → x ≡ delays n
delay-left zero both-cut refl = refl
delay-left (suc n) (both-delay p) refl = cong delay (delay-left n p refl)

divergence : {m : Machine S A X} {n : Machine S B Y} {x : X} {y : Y} →
             (V : A → B → Set r) →
             ((p : Probe S) → Agrees V (observe p m x) (observe p n y)) →
             (Diverges m x → Diverges n y) × (Diverges n y → Diverges m x)
divergence V experiments =
  (λ dx k → delay-right k (experiments (silent-probe k)) (dx k)) ,
  (λ dy k → delay-left k (experiments (silent-probe k)) (dy k))
