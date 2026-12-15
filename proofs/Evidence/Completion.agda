{-# OPTIONS --safe --without-K #-}

module Evidence.Completion where

open import Foundation
open import Inference.Unique
open import Inference.Overload using (Priority; prefer; no-fallback)
open import Effects.Tree

private
  variable
    i j k : Level
    A : Set i
    S : Signature

-- The first argument is the recorded stable subject. There is no
-- operation to enumerate the environment looking for an unrelated record.
module Evidence {i j} {X : Set i} (P : X → Set j)
                (locals fields : (x : X) → P x → Set) where
  search : (x : X) → Outcome (locals x) → Outcome (fields x) →
           Outcome (Priority (locals x) (fields x))
  search x = prefer

  local-first : ∀ {x l f p} → Completed (search x l f) p →
                (q : P x) → locals x q → p ≡ q
  local-first {l = l} {f} = no-fallback {p = l} {q = f}

  projected : ∀ {x l f p} → Completed (search x l f) p →
              ((q : P x) → ¬ locals x q) → fields x p
  projected {p = p} completed absent with sound completed
  ... | inl local = abort (absent p local)
  ... | inr (_ , field-proof) = field-proof

-- Exactly one chosen action per slot. A default is already a fixed
-- choice. A synthesized proof needs the certificate for that goal.
data Fill (S : Signature) (X : Set i) : Set (lsuc i) where
  given default : Tree S X → Fill S X
  inferred : {P : X → Set} {o : Outcome P} {x : X} → Completed o x → Fill S X

supply : Fill S A → Tree S A
supply (given t) = t
supply (default t) = t
supply (inferred {x = x} _) = done x

-- The type of the remaining telescope is specialized to the collected
-- fields. Only a strict suffix is passed to recursive calls.
data Plan (S : Signature) (i : Level) : Set i → Set (lsuc i) where
  stop : ∀ {X} → Plan S i X
  slot : ∀ {X} (P : X → Set i) → ((x : X) → Fill S (P x)) →
         Plan S i (Σ X P) → Plan S i X

Output : {A : Set i} → Plan S i A → Set i
Output {A = X} stop = X
Output (slot P choose rest) = Output rest

base : {A : Set i} (p : Plan S i A) → Output p → A
base stop x = x
base (slot P choose rest) r = fst (base rest r)

assemble : {A : Set i} (p : Plan S i A) → A → Tree S (Output p)
assemble stop x = done x
assemble (slot P choose rest) x = supply (choose x) >>= λ y → assemble rest (x , y)

-- Source evaluated first, then the chosen fields in dependency order.
-- The alternative implementation adds one binding at a time.
expand : {A : Set i} (p : Plan S i A) → Tree S A → Tree S (Output p)
expand stop t = t
expand (slot P choose rest) t = expand rest (save t (λ x → supply (choose x)))

open-fields : {A : Set i} (p : Plan S i A) (t : Tree S A) →
              expand p t ≈ (t >>= assemble p)
open-fields stop t = flip (right-id t)
open-fields (slot P choose rest) t =
  chain (open-fields rest (save t (λ x → supply (choose x))))
    (chain (associate t (λ x → supply (choose x) >>= λ y → done (x , y)) (assemble rest))
      (congruent _ _ (same t) λ x →
        associate (supply (choose x)) (λ y → done (x , y)) (assemble rest)))

-- Proof without any host assumption. Every normally returned value has
-- the original input as its base at the end of every possible reply trace.
data Returns {i} {S : Signature} {X : Set i} (P : X → Set i) : Tree S X → Set i where
  value : ∀ {v} → P v → Returns P (done v)
  all-replies : ∀ {op k} → ((r : Reply S op) → Returns P (k r)) → Returns P (ask op k)

bind-returns : {A B : Set i} {P : B → Set i} (x : Tree S A) (k : A → Tree S B) →
               ((a : A) → Returns P (k a)) → Returns P (x >>= k)
bind-returns (done a) k ok = ok a
bind-returns (ask c h) k ok = all-replies (λ r → bind-returns (h r) k ok)

map-returns : {X : Set i} {P Q : X → Set i} {t : Tree S X} →
              (∀ x → P x → Q x) → Returns P t → Returns Q t
map-returns f (value p) = value (f _ p)
map-returns f (all-replies h) = all-replies λ r → map-returns f (h r)

preserves : {X : Set i} (p : Plan S i X) (x : X) →
            Returns (λ record-value → base p record-value ≡ x) (assemble p x)
preserves stop x = value refl
preserves (slot P choose rest) x =
  bind-returns (supply (choose x)) (λ y → assemble rest (x , y)) λ y →
    map-returns (λ v → cong fst) (preserves rest (x , y))
