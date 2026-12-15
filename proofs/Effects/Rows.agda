{-# OPTIONS --safe --without-K #-}

module Effects.Rows where

open import Foundation
open import Effects.Tree
open import Effects.Handler

private
  variable
    i j : Level
    A : Set i
    B : Set j
    S T U : Signature

-- A routing must preserve the entire dependent reply type. It cannot
-- narrow the result of a primitive or add an answer to an empty fibre.
record Route (S T : Signature) : Set₁ where
  constructor route
  field
    send : Command S → Command T
    replies : (q : Command S) → Reply T (send q) ≡ Reply S q

open Route public

first : Route S (S ⊕ T)
first = route inl λ q → refl

second : Route T (S ⊕ T)
second = route inr λ q → refl

merge : Route S U → Route T U → Route (S ⊕ T) U
merge l r = route (λ { (inl q) → send l q ; (inr q) → send r q })
                  (λ { (inl q) → replies l q ; (inr q) → replies r q })

identity : Route S S
identity = route id (λ _ → refl)

collapse : Route (S ⊕ S) S
collapse = merge identity identity

compose : Route S T → Route T U → Route S U
compose f g = route (send g ∘ send f) (λ q → trans (replies g (send f q)) (replies f q))

widen : Route S T → Tree S A → Tree T A
widen f (done x) = done x
widen f (ask q k) = ask (send f q) λ r → widen f (k (cast (replies f q) r))

widen-id : (x : Tree S A) → widen identity x ≈ x
widen-id (done a) = result refl
widen-id (ask c k) = step c λ r → widen-id (k r)

widen-cong : (f : Route S T) {x y : Tree S A} → x ≈ y → widen f x ≈ widen f y
widen-cong f (result refl) = result refl
widen-cong f (step c p) = step (send f c) λ r → widen-cong f (p (cast (replies f c) r))

cast-compose : {X Y Z : Set} (p : X ≡ Y) (q : Y ≡ Z) (x : X) →
               cast q (cast p x) ≡ cast (trans p q) x
cast-compose refl q x = refl

widen-compose : (f : Route S T) (g : Route T U) (x : Tree S A) →
                widen g (widen f x) ≈ widen (compose f g) x
widen-compose f g (done a) = result refl
widen-compose f g (ask q k) = step (send g (send f q)) λ r →
  subst (λ z → widen g (widen f (k (cast (replies f q) (cast (replies g (send f q)) r))))
             ≈ widen (compose f g) (k z))
        (cast-compose (replies g (send f q)) (replies f q) r)
        (widen-compose f g (k (cast (replies f q) (cast (replies g (send f q)) r))))

widen-bind : (f : Route S T) (x : Tree S A) (k : A → Tree S B) →
             widen f (x >>= k) ≈ (widen f x >>= λ a → widen f (k a))
widen-bind f (done a) k = same (widen f (k a))
widen-bind f (ask c h) k = step (send f c) λ r → widen-bind f (h (cast (replies f c) r)) k

-- The right injection is the abstract source. The theorem quantifies
-- over all arm implementations, even aborting ones, and all responses.
tunnel : (arms : Arms S T A) (x : Tree T A) →
         handle done arms (widen second x) ≈ x
tunnel arms (done a) = result refl
tunnel arms (ask c k) = step c λ r → tunnel arms (k r)

-- Reinstating the entire inner handler around the remaining computation
-- is essential when the next node uses a concrete source.
reinstall : (arms : Arms S T B) (ret : A → Tree T B)
            (outer : Command T) (inner : Command S)
            (k : Reply T outer → Reply S inner → Tree (S ⊕ T) A) →
            handle ret arms (ask (inr outer) λ r → ask (inl inner) (k r)) ≡
            ask outer (λ r → arms inner >>= execute (λ s → handle ret arms (k r s)))
reinstall arms ret outer inner k = refl

relay : (f : Route T U) (arms : Arms S U A) (x : Tree T A) →
        handle done arms (widen (compose f second) x) ≈ widen f x
relay f arms x = chain (handle-cong done arms (flip (widen-compose f second x)))
                       (tunnel arms (widen f x))

-- Label membership defines a preorder, distinct from the origin chosen
-- by an elaborated call. The union carries witnesses of both origins.
module Bounds {Label : Set} (interface : Label → Signature) where
  Row : Set₁
  Row = Label → Set

  infix 4 _⊆_
  infixr 6 _∪_

  _⊆_ : Row → Row → Set
  E ⊆ F = (l : Label) → E l → F l

  _∪_ : Row → Row → Row
  (E ∪ F) l = E l ⊎ F l

  lower-left : ∀ {E F} → E ⊆ (E ∪ F)
  lower-left l = inl

  lower-right : ∀ {E F} → F ⊆ (E ∪ F)
  lower-right l = inr

  least : ∀ {E F G} → E ⊆ G → F ⊆ G → (E ∪ F) ⊆ G
  least p q l (inl x) = p l x
  least p q l (inr y) = q l y

  duplicate : ∀ {E} → (E ∪ E) ⊆ E
  duplicate = least (λ _ → id) (λ _ → id)

  commute : ∀ {E F} → (E ∪ F) ⊆ (F ∪ E)
  commute = least lower-right lower-left

  carrier : Row → Signature
  carrier E = signature (Σ Label (λ l → E l × Command (interface l)))
                        (λ { (l , _ , q) → Reply (interface l) q })

  include : ∀ {E F} → E ⊆ F → Route (carrier E) (carrier F)
  include p = route (λ { (l , tag , q) → l , p l tag , q }) (λ _ → refl)

  same-label : ∀ {E F} (p : E ⊆ F) (q : Command (carrier E)) →
               fst (send (include p) q) ≡ fst q
  same-label p (l , _ , _) = refl

  -- Contravariant inputs, covariant results, and a larger public bound.
  adapt : ∀ {E F} {X : Set i} {Y : Set j} {k m}
          {P : X → Set k} {Q : Y → Set m} →
          E ⊆ F → (pre : Y → X) → ((y : Y) → P (pre y) → Q y) →
          Arrow (carrier E) X P → Arrow (carrier F) Y Q
  adapt inc pre post f y = widen (include inc) (f (pre y)) >>= λ v → done (post y v)

-- A returned callback is a value over sources. A provider is supplied to
-- each activation, never retained from the activation that returned it.
activate : Host T → Arms S T A → Tree T A → A
activate h arms x = answer h (handle done arms (widen second x))

answer-cong : (h : Host S) {x y : Tree S A} → x ≈ y → answer h x ≡ answer h y
answer-cong h (result refl) = refl
answer-cong h (step c p) = answer-cong h (p (h c))

fresh : (h : Host T) (arms : Arms S T A) (x : Tree T A) →
        activate h arms x ≡ answer h x
fresh h arms x = answer-cong h (tunnel arms x)

-- Concrete counterexample to contracting equal labels before handling.
read : Signature
read = signature ⊤ (λ _ → ℕ)

local : Arms read read ℕ
local tt = done (resume 1 done)

separate : answer (λ _ → 40) (handle done local (widen second (request read tt))) ≡ 40
separate = refl

intercept : answer (λ _ → 40) (handle done local (widen first (request read tt))) ≡ 1
intercept = refl

distinct : ¬ (send (second {T = read} {S = read}) tt ≡ send (first {S = read} {T = read}) tt)
distinct ()
