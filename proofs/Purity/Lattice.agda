{-# OPTIONS --safe --without-K #-}

module Purity.Lattice where

open import Foundation
open import Task.Tree using (Signature; signature; ∅)
open import Purity.Partial as P using (Step; halt; tick; send; Machine; observe; result; event; cut; Diverges; module Termination)

-- Spore's Purity sort is a two-element bounded join-semilattice:
-- Pure <= Runtime, with join Pure \/ p = p and Runtime \/ _ = Runtime.
data Purity : Set where
  pure    : Purity
  runtime : Purity

private
  variable
    p q r s : Purity

infix 4 _≤_
data _≤_ : Purity → Purity → Set where
  pure-bot    : ∀ {p} → pure ≤ p
  runtime-top : runtime ≤ runtime

_≤?_ : (p q : Purity) → Dec (p ≤ q)
pure ≤? q = yes pure-bot
runtime ≤? pure = no (λ ())
runtime ≤? runtime = yes runtime-top

≤-refl : (p : Purity) → p ≤ p
≤-refl pure = pure-bot
≤-refl runtime = runtime-top

≤-antisym : p ≤ q → q ≤ p → p ≡ q
≤-antisym {pure} {pure} _ _ = refl
≤-antisym {pure} {runtime} _ ()
≤-antisym {runtime} {pure} () _
≤-antisym {runtime} {runtime} _ _ = refl

≤-trans : p ≤ q → q ≤ r → p ≤ r
≤-trans pure-bot _ = pure-bot
≤-trans runtime-top e = e

infixr 6 _∨_
_∨_ : Purity → Purity → Purity
pure ∨ q = q
runtime ∨ _ = runtime

∨-idem : (p : Purity) → p ∨ p ≡ p
∨-idem pure = refl
∨-idem runtime = refl

∨-comm : (p q : Purity) → p ∨ q ≡ q ∨ p
∨-comm pure pure = refl
∨-comm pure runtime = refl
∨-comm runtime pure = refl
∨-comm runtime runtime = refl

∨-assoc : (p q r : Purity) → (p ∨ q) ∨ r ≡ p ∨ (q ∨ r)
∨-assoc pure q r = refl
∨-assoc runtime q r = refl

∨-pure-left : (p : Purity) → pure ∨ p ≡ p
∨-pure-left p = refl

∨-pure-right : (p : Purity) → p ∨ pure ≡ p
∨-pure-right pure = refl
∨-pure-right runtime = refl

∨-runtime-left : (p : Purity) → runtime ∨ p ≡ runtime
∨-runtime-left p = refl

∨-runtime-right : (p : Purity) → p ∨ runtime ≡ runtime
∨-runtime-right pure = refl
∨-runtime-right runtime = refl

∨-left : (p q : Purity) → p ≤ (p ∨ q)
∨-left pure q = pure-bot
∨-left runtime q = runtime-top

∨-right : (p q : Purity) → q ≤ (p ∨ q)
∨-right pure q = ≤-refl q
∨-right runtime pure = pure-bot
∨-right runtime runtime = runtime-top

∨-lub : p ≤ r → q ≤ r → (p ∨ q) ≤ r
∨-lub pure-bot hr = hr
∨-lub runtime-top _ = runtime-top

∨-mono : p ≤ r → q ≤ s → (p ∨ q) ≤ (r ∨ s)
∨-mono hp hq = ∨-lub (≤-trans hp (∨-left _ _)) (≤-trans hq (∨-right _ _))

-- Purity polymorphism: pure total functions embed covariantly into Runtime
-- step machines, while Runtime computations may diverge silently or issue
-- host effects and therefore cannot enter the Pure proof kernel.
RuntimeFn : Signature → Set → Set → Set → Set
RuntimeFn S X A B = A → Machine S B X × X

embed-pure : {S : Signature} {A B : Set} → (A → B) → RuntimeFn S A A B
embed-pure f a = (λ x → halt (f x)) , a

embed-certifies : {S : Signature} {A B : Set} (f : A → B) (a : A) →
                  Termination.Certificate (fst (embed-pure {S = S} f a)) (snd (embed-pure {S = S} f a))
embed-certifies f a = Termination.returns (f a) refl

-- A general-recursive runtime function `fn loop() ~> Empty { loop() }`
-- inhabits RuntimeFn ∅ ⊤ ⊤ ⊥, yet cannot be certified Pure.
loop-empty : RuntimeFn ∅ ⊤ ⊤ ⊥
loop-empty tt = (λ _ → tick tt) , tt

loop-diverges : Diverges (fst (loop-empty tt)) (snd (loop-empty tt))
loop-diverges zero = refl
loop-diverges (suc n) = cong P.delay (loop-diverges n)

loop-not-pure : ¬ Termination.Certificate (fst (loop-empty tt)) (snd (loop-empty tt))
loop-not-pure = Termination.self-edge (fst (loop-empty tt)) refl

-- Separation from pure η: every two pure functions `⊤ -> ⊤` agree on `tt`,
-- whereas two `⊤ ~> ⊤` runtime functions can have distinguishable traces.
-- Therefore `~>` cannot be erased to `->` in the proof or cubical kernel.
module Separation where
  Log : Signature
  Log = signature ⊤ (λ _ → ⊤)

  quiet : Machine Log ⊤ Bool
  quiet _ = halt tt

  noisy : Machine Log ⊤ Bool
  noisy true  = send tt (λ _ → false)
  noisy false = halt tt

  probe-one : P.Probe Log
  probe-one = P.more P.stop (λ _ → (λ _ → P.stop) , inr tt)

  pure-eta : (f g : ⊤ → ⊤) → f tt ≡ g tt
  pure-eta f g = refl

  runtime-distinct : ¬ (observe probe-one quiet true ≡ observe probe-one noisy true)
  runtime-distinct ()
