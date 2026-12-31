{-# OPTIONS --safe --without-K #-}

module Data.SizeChange where

open import Foundation
open import Arithmetic.Natural
open import Data.WellFounded using (WF; module Measure)
open import Data.Dickson using (Fin; first; more; Vector; _⊑_; Good; step; total; pullback;
                               restrict; union; dickson; accessible)
open import Data.Matrix
open import Data.FinitePowers using (module Powers)

private
  variable
    n : ℕ
    Q X : Set

Strict : Matrix n → Set
Strict M = Σ _ λ i → Fact (entry M i i) true

-- The finite part of the check can compute witnesses. A closure bound
-- or a timeout supplies neither premise of the soundness theorem.
strict? : (M : Matrix n) → Dec (Strict M)
strict? {n} M = find n (λ i → i)
  where
  find : (k : ℕ) (f : Fin k → Fin n) → Dec (Σ (Fin k) λ i → Fact (entry M (f i) (f i)) true)
  find zero f = no λ { (() , _) }
  find (suc k) f with strong? (entry M (f first) (f first))
    where
    strong? : (a : Grade) → Dec (Fact a true)
    strong? strong = yes decrease
    strong? unknown = no λ ()
    strong? weak = no λ ()
  ... | yes p = yes (first , p)
  ... | no p with find k (λ i → f (more i))
  ...   | yes (i , q) = yes (more i , q)
  ...   | no q = no λ where
    (first , h) → p h
    (more i , h) → q (i , h)

-- Functions with fewer parameters use unknown padding. Edges contain
-- only nonempty paths. The two certificates quantify over every stored
-- composition and every idempotent self-summary, including new ones.
record Closure (Q : Set) (n : ℕ) : Set where
  field
    edges : Q → Q → List (Matrix n)
    closed : ∀ {a b c M N} → At M (edges a b) → At N (edges b c) → At (M ∙ N) (edges a c)
    loops : ∀ {a M} → At M (edges a a) → M ∙ M ≡ M → Strict M

-- Repetition of a stored self-summary eventually exposes a strict
-- diagonal. Only the finite certificate matters here. Both numerical
-- measures and higher-order structural descent use this same power.
module Repetition {Q : Set} {n : ℕ} (graph : Closure Q n) (a : Q) (M : Matrix n)
    (member : At M (Closure.edges graph a a)) where
  open Closure graph
  module P = Powers _∙_ associative M
  open P public using (power)

  private
    stores : ∀ k → At (power k) (edges a a)
    stores zero = member
    stores (suc k) = closed {a} {a} {a} member (stores k)

  strict-power : Σ ℕ λ k → Strict (power k)
  strict-power with P.idempotent (edges a a) stores
  ... | k , e = k , loops {a} (stores k) e

module Sound {Q : Set} {n : ℕ} (graph : Closure Q n) where
  open Closure graph

  -- A nondecreasing same-function pair could replay the numerical
  -- constraints of its summary arbitrarily often. One of those powers
  -- must be idempotent, contradicting the checked strict diagonal.
  excludes : ∀ {a M x y} → At M (edges a a) → Obeys M x y → ¬ (x ⊑ y)
  excludes {a} {M} {x} {y} member ok growth = impossible strict-power
    where
    open Repetition graph a M member using (power; strict-power)

    replay : Obeys M x x
    replay i j {false} p = ≤-trans (growth j) (ok i j p)
    replay i j {true} p = ≤-trans (rise (growth j)) (ok i j p)

    repeat : ∀ k → Obeys (power k) x x
    repeat zero = replay
    repeat (suc k) = combine M (power k) {x} {x} {x} replay (repeat k)

    impossible : (Σ ℕ λ k → Strict (power k)) → ⊥
    impossible (k , i , p) = strict (repeat k i i p)

  module Calls {X : Set} (name : X → Q) (size : X → Vector n)
               (names : List Q) (listed : ∀ x → At (name x) names) where
    Embeds : X → X → Set
    Embeds x y = (name x ≡ name y) × (size x ⊑ size y)

    -- A finite union handles mutual calls without defining an order on
    -- declaration names. It also covers several entry points per group.
    cover : (qs : List Q) → Good Embeds (λ x → At (name x) qs)
    cover [] = step λ where _ ()
    cover (q ∷ qs) = restrict split-head (union (one q) (cover qs))
      where
      one : (q : Q) → Good Embeds (λ x → name x ≡ q)
      one q = restrict (λ eq → eq , tt) (homogeneous (dickson n))
        where
        homogeneous : ∀ {V} → Good (_⊑_ {n}) V →
                      Good Embeds (λ x → (name x ≡ q) × V (size x))
        homogeneous (step f) = step λ x (eq , u) →
          restrict (λ { ((eq′ , v) , avoid) → eq′ , v ,
                         (λ p → avoid (trans eq (sym eq′) , p)) })
                   (homogeneous (f (size x) u))

      split-head : ∀ {x} → At (name x) (q ∷ qs) → (name x ≡ q) ⊎ At (name x) qs
      split-head here = inl refl
      split-head (there p) = inr p

    Path : X → X → Set
    Path y x = Σ (Matrix n) λ M → At M (edges (name x) (name y)) × Obeys M (size x) (size y)

    join : ∀ {x y z} → Path y x → Path z y → Path z x
    join {x} {y} {z} (M , p , a) (N , q , b) =
      M ∙ N , closed {name x} {name y} {name z} p q ,
      combine M N {size x} {size y} {size z} a b

    bad : ∀ {x y} → Path y x → ¬ Embeds x y
    bad {x} {y} (M , p , ok) (eq , grow) = excludes {name x} {M} {size x} {size y}
      (subst (λ z → At M (edges (name x) z)) (sym eq) p) ok grow

    termination : WF Path
    termination = accessible join bad (restrict (λ {x} _ → listed x) (cover names))

    -- Only actual calls require a witness. A closure obtained but never
    -- invoked contributes no call edge.
    checked : (Call : X → X → Set) → (∀ {x y} → Call y x → Path y x) → WF Call
    checked Call sound = Measure.sound {R = Call} {S = Path} id sound termination
