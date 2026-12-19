{-# OPTIONS --safe --without-K #-}

module Task.Structured where

open import Foundation
open import Task.Tree using (Protocol; Command; Reply; ∅; Host)

private
  variable
    u v w : Level
    S : Protocol u v
    A : Set w

-- Uninterruptible cleanup tree matching `task.Cleanup` in spec/stdlib/task.sp.
-- Unlike `Task`, `Cleanup` carries no cancellable concurrency combinators and
-- always finishes with ⊤ once the host answers each step.
data Cleanup {u v} (S : Protocol u v) : Set (u ⊔ v) where
  done : Cleanup S
  step : (q : Command S) → (Reply S q → Cleanup S) → Cleanup S

noop : Cleanup S
noop = done

cleanup-request : ∀ {u v} (S : Protocol u v) (q : Command S) → Cleanup S
cleanup-request S q = step q (λ _ → done)

infixr 5 _thenᶜ_
_thenᶜ_ : Cleanup S → Cleanup S → Cleanup S
done thenᶜ after = after
step q k thenᶜ after = step q (λ r → k r thenᶜ after)

data _≈ᶜ_ {u v} {S : Protocol u v} : Cleanup S → Cleanup S → Set (u ⊔ v) where
  done : done ≈ᶜ done
  step : (q : Command S) {f g : Reply S q → Cleanup S} →
         ((r : Reply S q) → f r ≈ᶜ g r) → step q f ≈ᶜ step q g

sameᶜ : (c : Cleanup S) → c ≈ᶜ c
sameᶜ done = done
sameᶜ (step q k) = step q (λ r → sameᶜ (k r))

right-idᶜ : (c : Cleanup S) → (c thenᶜ done) ≈ᶜ c
right-idᶜ done = done
right-idᶜ (step q k) = step q (λ r → right-idᶜ (k r))

assocᶜ : (a b c : Cleanup S) → ((a thenᶜ b) thenᶜ c) ≈ᶜ (a thenᶜ (b thenᶜ c))
assocᶜ done b c = sameᶜ (b thenᶜ c)
assocᶜ (step q k) b c = step q (λ r → assocᶜ (k r) b c)

run-cleanup : Host S → Cleanup S → List (Command S)
run-cleanup h done = []
run-cleanup h (step q k) = q ∷ run-cleanup h (k (h q))

run-cleanup-then : (h : Host S) (a b : Cleanup S) →
                   run-cleanup h (a thenᶜ b) ≡ run-cleanup h a ++ run-cleanup h b
run-cleanup-then h done b = refl
run-cleanup-then h (step q k) b = cong (q ∷_) (run-cleanup-then h (k (h q)) b)

-- Well-founded structured task tree matching `task.Task` in spec/stdlib/task.sp.
-- The request, reply and result levels vary independently. Storing a
-- result-level type in a constructor contributes its successor.
data Task {u v w} (S : Protocol u v) (A : Set w) : Set (u ⊔ v ⊔ lsuc w) where
  done    : A → Task S A
  suspend : (q : Command S) → (Reply S q → Task S A) → Task S A
  bracket : (Inner : Set w) → (acquire : Command S) →
            (Reply S acquire → Task S Inner) →
            (Reply S acquire → Cleanup S) →
            (Inner → Task S A) → Task S A
  race    : (Branch : Set w) → Task S Branch → Task S Branch →
            (Branch → Task S A) → Task S A
  all     : (Item : Set w) → List (Task S Item) →
            (List Item → Task S A) → Task S A

-- `bind` extends ONLY the outer `next` continuation on `bracket`, `race`,
-- and `all`, so resource release and loser cancellation strictly precede
-- any continuation attached outside the scope.
infixl 1 _>>=ᵗ_
_>>=ᵗ_ : ∀ {w} {A B : Set w} → Task S A → (A → Task S B) → Task S B
done a >>=ᵗ f = f a
suspend q k >>=ᵗ f = suspend q (λ r → k r >>=ᵗ f)
bracket Inner acq u rel k >>=ᵗ f = bracket Inner acq u rel (λ x → k x >>=ᵗ f)
race Branch l r k >>=ᵗ f = race Branch l r (λ w → k w >>=ᵗ f)
all Item xs k >>=ᵗ f = all Item xs (λ ys → k ys >>=ᵗ f)

map-task : ∀ {w} {A B : Set w} → (A → B) → Task S A → Task S B
map-task f t = t >>=ᵗ (λ a → done (f a))

-- A raw dependent request can choose any result level. General bind
-- still quantifies over one common level for the two result types.
request-then : ∀ {u v w} {A : Set w} (S : Protocol u v) (q : Command S) →
               (Reply S q → Task S A) → Task S A
request-then S q next = suspend q next

task-request : ∀ {u v} (S : Protocol u v) (q : Command S) → Task S (Reply S q)
task-request S q = request-then S q done

-- When ordinary bind is available it yields exactly the same task.
same-level-request : ∀ {u v} {A : Set v} (S : Protocol u v) (q : Command S)
                     (k : Reply S q → Task S A) →
                     (task-request S q >>=ᵗ k) ≡ request-then S q k
same-level-request S q k = refl

with-resource : (acq : Command S) →
                (Reply S acq → Task S A) →
                (Reply S acq → Cleanup S) → Task S A
with-resource {A = A} acq u rel = bracket A acq u rel done

-- Only the derived combinator tags the alternatives. The constructor
-- passes a single value of the common branch type to its continuation.
race-pair : ∀ {w} {A B : Set w} → Task S A → Task S B → Task S (A ⊎ B)
race-pair {A = A} {B = B} l r = race (A ⊎ B) (map-task inl l) (map-task inr r) done

all-list : List (Task S A) → Task S (List A)
all-list {A = A} xs = all A xs done

sequence : List (Task S A) → Task S (List A)
sequence [] = done []
sequence (t ∷ ts) = t >>=ᵗ (λ x → sequence ts >>=ᵗ (λ xs → done (x ∷ xs)))

-- Definitional scoping laws: attaching an outer continuation never moves
-- code inside a `bracket`, `race`, or `all` boundary.
bind-bracket-scope : ∀ {w} {A B : Set w} (Inner : Set w) (acq : Command S)
                     (u : Reply S acq → Task S Inner)
                     (rel : Reply S acq → Cleanup S)
                     (k : Inner → Task S A) (f : A → Task S B) →
                     (bracket Inner acq u rel k >>=ᵗ f) ≡
                     bracket Inner acq u rel (λ x → k x >>=ᵗ f)
bind-bracket-scope Inner acq u rel k f = refl

bind-race-scope : ∀ {w} {A B : Set w} (Branch : Set w) (l r : Task S Branch)
                  (k : Branch → Task S A) (f : A → Task S B) →
                  (race Branch l r k >>=ᵗ f) ≡ race Branch l r (λ w → k w >>=ᵗ f)
bind-race-scope Branch l r k f = refl

bind-all-scope : ∀ {w} {A B : Set w} (Item : Set w) (xs : List (Task S Item))
                 (k : List Item → Task S A) (f : A → Task S B) →
                 (all Item xs k >>=ᵗ f) ≡ all Item xs (λ ys → k ys >>=ᵗ f)
bind-all-scope Item xs k f = refl

-- Pure consistency: a structured `Task` over the empty signature `∅`
-- always reduces to a pure value, so `Task ∅ ⊥` is uninhabited.
run-empty : Task ∅ A → A
run-empty-list : List (Task ∅ A) → List A

run-empty (done a) = a
run-empty (suspend () _)
run-empty (bracket _ () _ _ _)
run-empty (race _ l _ k) = run-empty (k (run-empty l))
run-empty (all _ xs k) = run-empty (k (run-empty-list xs))

run-empty-list [] = []
run-empty-list (t ∷ ts) = run-empty t ∷ run-empty-list ts

consistent : Task ∅ ⊥ → ⊥
consistent = run-empty

-- Pure deterministic simulation over a total Host (left-biased for `race`).
sequential : Host S → Task S A → A
sequential-list : Host S → List (Task S A) → List A

sequential h (done a) = a
sequential h (suspend q k) = sequential h (k (h q))
sequential h (bracket _ acq u _ k) = sequential h (k (sequential h (u (h acq))))
sequential h (race _ l _ k) = sequential h (k (sequential h l))
sequential h (all _ xs k) = sequential h (k (sequential-list h xs))

sequential-list h [] = []
sequential-list h (t ∷ ts) = sequential h t ∷ sequential-list h ts

sequential-request : (h : Host S) (q : Command S) (k : Reply S q → Task S A) →
  sequential h (request-then S q k) ≡ sequential h (k (h q))
sequential-request h q k = refl

sequential-bind : ∀ {w} {A B : Set w} (h : Host S) (t : Task S A) (f : A → Task S B) →
                  sequential h (t >>=ᵗ f) ≡ sequential h (f (sequential h t))
sequential-bind h (done a) f = refl
sequential-bind h (suspend q k) f = sequential-bind h (k (h q)) f
sequential-bind h (bracket _ acq u _ k) f =
  sequential-bind h (k (sequential h (u (h acq)))) f
sequential-bind h (race _ l _ k) f = sequential-bind h (k (sequential h l)) f
sequential-bind h (all _ xs k) f = sequential-bind h (k (sequential-list h xs)) f

-- Pointwise structural equivalence of Tasks (without function extensionality).
data _≈ᵗ_ {u v w} {S : Protocol u v} {A : Set w} : Task S A → Task S A → Set (u ⊔ v ⊔ lsuc w)
data AllRel {u v w} {S : Protocol u v} {A : Set w} : List (Task S A) → List (Task S A) → Set (u ⊔ v ⊔ lsuc w)

data _≈ᵗ_ {u} {v} {w} {S} {A} where
  done : {a : A} → done a ≈ᵗ done a
  suspend : (q : Command S) {f g : Reply S q → Task S A} →
            ((r : Reply S q) → f r ≈ᵗ g r) → suspend q f ≈ᵗ suspend q g
  bracket : (Inner : Set w) (acq : Command S)
            {u₁ u₂ : Reply S acq → Task S Inner}
            {rel₁ rel₂ : Reply S acq → Cleanup S}
            {k₁ k₂ : Inner → Task S A} →
            ((r : Reply S acq) → u₁ r ≈ᵗ u₂ r) →
            ((r : Reply S acq) → rel₁ r ≈ᶜ rel₂ r) →
            ((x : Inner) → k₁ x ≈ᵗ k₂ x) →
            bracket Inner acq u₁ rel₁ k₁ ≈ᵗ bracket Inner acq u₂ rel₂ k₂
  race : (Branch : Set w) {l₁ l₂ r₁ r₂ : Task S Branch}
         {k₁ k₂ : Branch → Task S A} →
         l₁ ≈ᵗ l₂ → r₁ ≈ᵗ r₂ → ((w : Branch) → k₁ w ≈ᵗ k₂ w) →
         race Branch l₁ r₁ k₁ ≈ᵗ race Branch l₂ r₂ k₂
  all : (Item : Set w) {xs₁ xs₂ : List (Task S Item)}
        {k₁ k₂ : List Item → Task S A} →
        AllRel xs₁ xs₂ → ((ys : List Item) → k₁ ys ≈ᵗ k₂ ys) →
        all Item xs₁ k₁ ≈ᵗ all Item xs₂ k₂

data AllRel {u} {v} {w} {S} {A} where
  []  : AllRel [] []
  _∷_ : {x y : Task S A} {xs ys : List (Task S A)} →
        x ≈ᵗ y → AllRel xs ys → AllRel (x ∷ xs) (y ∷ ys)

sameᵗ : (t : Task S A) → t ≈ᵗ t
same-listᵗ : (xs : List (Task S A)) → AllRel xs xs

sameᵗ (done a) = done
sameᵗ (suspend q k) = suspend q (λ r → sameᵗ (k r))
sameᵗ (bracket Inner acq u rel k) =
  bracket Inner acq (λ r → sameᵗ (u r)) (λ r → sameᶜ (rel r)) (λ x → sameᵗ (k x))
sameᵗ (race Branch l r k) = race Branch (sameᵗ l) (sameᵗ r) (λ w → sameᵗ (k w))
sameᵗ (all Item xs k) = all Item (same-listᵗ xs) (λ ys → sameᵗ (k ys))

same-listᵗ [] = []
same-listᵗ (x ∷ xs) = sameᵗ x ∷ same-listᵗ xs

right-idᵗ : (t : Task S A) → (t >>=ᵗ done) ≈ᵗ t
right-idᵗ (done a) = done
right-idᵗ (suspend q k) = suspend q (λ r → right-idᵗ (k r))
right-idᵗ (bracket Inner acq u rel k) =
  bracket Inner acq (λ r → sameᵗ (u r)) (λ r → sameᶜ (rel r)) (λ x → right-idᵗ (k x))
right-idᵗ (race Branch l r k) =
  race Branch (sameᵗ l) (sameᵗ r) (λ w → right-idᵗ (k w))
right-idᵗ (all Item xs k) =
  all Item (same-listᵗ xs) (λ ys → right-idᵗ (k ys))

assocᵗ : ∀ {w} {A B C : Set w} (t : Task S A) (f : A → Task S B) (g : B → Task S C) →
         ((t >>=ᵗ f) >>=ᵗ g) ≈ᵗ (t >>=ᵗ λ a → f a >>=ᵗ g)
assocᵗ (done a) f g = sameᵗ (f a >>=ᵗ g)
assocᵗ (suspend q k) f g = suspend q (λ r → assocᵗ (k r) f g)
assocᵗ (bracket Inner acq u rel k) f g =
  bracket Inner acq (λ r → sameᵗ (u r)) (λ r → sameᶜ (rel r)) (λ x → assocᵗ (k x) f g)
assocᵗ (race Branch l r k) f g =
  race Branch (sameᵗ l) (sameᵗ r) (λ w → assocᵗ (k w) f g)
assocᵗ (all Item xs k) f g =
  all Item (same-listᵗ xs) (λ ys → assocᵗ (k ys) f g)
