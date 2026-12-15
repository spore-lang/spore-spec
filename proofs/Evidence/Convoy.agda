{-# OPTIONS --safe --without-K #-}

module Evidence.Convoy where

open import Foundation
open import Evidence.Decision
open import Arithmetic.Primitive using (When)
open import Effects.Tree using (Signature; Tree; ask; done; _>>=_; _≈_; same; congruent; step)

private
  variable
    i j k : Level
    A : Set i
    S : Signature

-- Every later pure test can use the bindings made by the previous one.
-- The outer evidence type is small even when the subjects are large.
data Checks (i : Level) : Set (lsuc i) where
  finish : Checks i
  test   : {B : Set i} → Choice B → (B → Checks i) → Checks i

success : Checks i → Bool
success finish = true
success (test miss more) = false
success (test (hit b) more) = success (more b)

Proof : Checks i → Set
Proof p = When (success p)

single : Choice A → Checks _
single p = test p (λ _ → finish)

single-intro : (p : Choice A) → Witness p → Proof (single p)
single-intro (hit b) w = w

single-elim : (p : Choice A) → Proof (single p) → Witness p
single-elim (hit b) w = w

establish : (p : Checks i) → Dec (Proof p)
establish finish = yes tt
establish (test miss more) = no λ ()
establish (test (hit b) more) = establish (more b)

proof-unique : (p : Checks i) → Subsingleton (Proof p)
proof-unique finish tt tt = refl
proof-unique (test miss more) ()
proof-unique (test (hit b) more) = proof-unique (more b)

-- Project the tail only under the original binding. This type rules out
-- exporting a hidden name into the common else branch.
parts : {A : Set i} (p : Choice A) (more : A → Checks i) → Proof (test p more) →
        Σ (Witness p) λ h → Proof (more (extract p h))
parts (hit b) more h = tt , h

combine : {A : Set i} (p : Choice A) (more : A → Checks i) →
          (h : Witness p) → Proof (more (extract p h)) → Proof (test p more)
combine (hit b) more h tail = tail

round-trip : {A : Set i} (p : Choice A) (more : A → Checks i) (h : Proof (test p more)) →
             combine p more (fst (parts p more h)) (snd (parts p more h)) ≡ h
round-trip (hit b) more h = refl

-- A failed tail refutes the group, without giving a refutation of every
-- component. The first test below has a witness even though the group fails.
counterexample : ¬ ((p : Choice ⊤) (q : ⊤ → Checks lzero) →
                    (¬ Proof (test p q)) → ¬ Witness p)
counterexample split = split (hit tt) (λ _ → test {B = ⊤} miss (λ _ → finish)) id tt

module Conditional {i j k} {X : Set i} (tests : X → Checks j)
                   (R : X → Set k) (s : X) where
  F : X → Set
  F v = Proof (tests v)

  Motive : X → Set k
  Motive v = (F v → F s) → (F s → F v) → R v

  -- The common target never mentions the locals of a failed list.
  -- Each hit passes the composed pair of maps to the smaller suffix.
  walk : (v : X) (yes-arm : F s → R v) (no-arm : ¬ F s → R v) →
         (t : Checks j) → (Proof t → F s) → (F s → Proof t) → R v
  walk v good bad finish up down = good (up tt)
  walk v good bad (test miss more) up down = bad down
  walk v good bad (test (hit x) more) up down =
    walk v good bad (more x) (up ∘ combine (hit x) more tt)
         (λ h → snd (parts (hit x) more (down h)))

  convoy : ((v : X) → F s → R v) → ((v : X) → ¬ F s → R v) →
           (v : X) → Motive v
  convoy good bad v = walk v (good v) (bad v) (tests v)

  -- Branches in the surface language may depend on the scrutinized v.
  -- The two identity maps are supplied only after elimination at s.
  named : (F s → R s) → (¬ F s → R s) → R s
  named good bad = walk s good bad (tests s) id id

  independent : (t : Checks j) (good bad : R s) → R s
  independent finish good bad = good
  independent (test miss more) good bad = bad
  independent (test (hit x) more) good bad = independent (more x) good bad

  erase-name : (t : Checks j) (up : Proof t → F s) (down : F s → Proof t)
               (good bad : R s) →
               walk s (λ _ → good) (λ _ → bad) t up down ≡ independent t good bad
  erase-name finish up down good bad = refl
  erase-name (test miss more) up down good bad = refl
  erase-name (test (hit x) more) up down good bad =
    erase-name (more x) (up ∘ combine (hit x) more tt)
               (λ h → snd (parts (hit x) more (down h))) good bad

  same-motive : (good bad : R s) →
                named (λ _ → good) (λ _ → bad) ≡ independent (tests s) good bad
  same-motive = erase-name (tests s) id id

-- Effectful subjects are sequenced before matching. The motive can refer
-- to the saved value, but re-eliminating its proof cannot re-run the tree.
module Saved {i j k} {S : Signature} {X : Set i}
             (tests : X → Checks j) (R : X → Set k) where
  inspect : Tree S X →
            ((x : X) → Proof (tests x) → Tree S (R x)) →
            ((x : X) → ¬ Proof (tests x) → Tree S (R x)) → Tree S (Σ X R)
  inspect t yes-arm no-arm = t >>= λ x →
    Conditional.named tests (λ a → Tree S (R a)) x (yes-arm x) (no-arm x) >>= λ y → done (x , y)

  ordinary : Tree S X → ((x : X) → Tree S (R x)) → ((x : X) → Tree S (R x)) →
             Tree S (Σ X R)
  ordinary t good bad = t >>= λ x →
    Conditional.independent tests (λ a → Tree S (R a)) x (tests x) (good x) (bad x) >>= λ y → done (x , y)

  once : (t : Tree S X) (g b : (x : X) → Tree S (R x)) →
         inspect t (λ x _ → g x) (λ x _ → b x) ≈ ordinary t g b
  once (done x) g b rewrite Conditional.same-motive tests (λ a → Tree S (R a)) x (g x) (b x) =
    same (ordinary (done x) g b)
  once (ask c h) g b = step c (λ r → once (h r) g b)

-- Unnamed lists may have effects at every position. A test and the
-- effectful suffix are kept separate until the success branch is selected.
data Sequence (S : Signature) (i : Level) : Set (lsuc i) where
  end : Sequence S i
  next : {B : Set i} → Tree S (Choice B) → (B → Sequence S i) → Sequence S i

check : Sequence S i → Tree S Bool
check end = done true
check (next t more) = t >>= λ where
  miss → done false
  (hit b) → check (more b)

skipped : {B : Set i} (more : B → Sequence S i) →
          check (next (done miss) more) ≡ done false
skipped more = refl

continued : {B : Set i} (b : B) (more : B → Sequence S i) →
            check (next (done (hit b)) more) ≡ check (more b)
continued b more = refl


-- Here a branch result cannot be given at the other index. The motive
-- carries the maps even while the subject remains neutral.
module Example (s : Bool) where
  R : Bool → Set
  R true = ℕ
  R false = ⊤

  P : Bool → Checks lzero
  P true = finish
  P false = test {B = ⊤} miss (λ _ → finish)

  open Conditional P R s

  eliminate : (Proof (P s) → ℕ) → ((¬ Proof (P s)) → ⊤) → (v : Bool) → Motive v
  eliminate good bad true up down = good (up tt)
  eliminate good bad false up down = bad down

  dependent : R s
  dependent = eliminate (λ _ → 3) (λ _ → tt) s id id
