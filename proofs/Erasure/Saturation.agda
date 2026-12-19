{-# OPTIONS --safe --without-K #-}

module Erasure.Saturation where

open import Foundation
open import Data.Decision using (Eq; at?; All; all?)
open import Arithmetic.Natural using (_≤_; rise; ≤-refl; unrise)
open import Evidence.Decision using (nat?)

-- Facts include activation, use of a binder, demand on a layout slot,
-- and projections or call results identified by their consumer. A
-- connection from p to q installed by an active node a is a rule with
-- premises [a, p] for q. A plain edge uses just one premise.
module System {A : Set} (eq : Eq A) where

  record Rule : Set where
    constructor _⇒_
    field
      conditions : List A
      consequence : A
  open Rule

  private
    variable
      x : A
      r s : Rule
      es fs gs : List Rule
      xs ys : List A

  Contains : List A → A → Set
  Contains xs x = At x xs

  Closed : (A → Set) → List Rule → Set
  Closed D es = ∀ {r} → At r es → All D (conditions r) → D (consequence r)

  data Remove (r : Rule) : List Rule → List Rule → Set where
    now : Remove r (r ∷ es) es
    later : Remove r es fs → Remove r (s ∷ es) (s ∷ fs)

  shortens : Remove r es fs → length es ≡ suc (length fs)
  shortens now = refl
  shortens (later d) = cong suc (shortens d)

  member : Remove r es fs → At r es
  member now = here
  member (later d) = there (member d)

  restore : Remove r es fs → At s fs → At s es
  restore now p = there p
  restore (later d) here = here
  restore (later d) (there p) = there (restore d p)

  reinsert : ∀ {D} → Remove r es fs → D (consequence r) → Closed D fs → Closed D es
  reinsert now x cs here _ = x
  reinsert now x cs (there ix) p = cs ix p
  reinsert (later d) x cs here p = cs here p
  reinsert (later d) x cs (there ix) p = reinsert d x (λ j → cs (there j)) ix p

  record Step (xs : List A) (es : List Rule) : Set where
    constructor fire
    field
      selected : Rule
      rest : List Rule
      remove : Remove selected es rest
      enabled : All (Contains xs) (conditions selected)
      fresh : ¬ At (consequence selected) xs

  Progress : List A → List Rule → Set
  Progress xs es = Closed (Contains xs) es ⊎ Step xs es

  skip : (e : Rule) → (All (Contains xs) (conditions e) → At (consequence e) xs) →
         Progress xs es → Progress xs (e ∷ es)
  skip e ok (inl cs) = inl λ where
    here → ok
    (there ix) → cs ix
  skip e ok (inr (fire r fs d a b)) = inr (fire r (e ∷ fs) (later d) a b)

  -- Skipped rules remain in the work list. One of the skipped premises
  -- may become true when a later rule fires.
  scan : (xs : List A) (es : List Rule) → Progress xs es
  scan xs [] = inl λ ()
  scan xs (e ∷ es) with all? (λ x → at? eq x xs) (conditions e) | at? eq (consequence e) xs
  ... | yes p | no ne = inr (fire e es now p ne)
  ... | yes p | yes h = skip e (λ _ → h) (scan xs es)
  ... | no ne | _ = skip e (λ p → abort (ne p)) (scan xs es)

  record Solution (xs : List A) (es : List Rule) : Set₁ where
    field
      facts : List A
      roots : All (Contains facts) xs
      closed : Closed (Contains facts) es
      least : ∀ {D : A → Set} → All D xs → Closed D es → All D facts

  open Solution public

  fixed : Closed (Contains xs) es → Solution xs es
  facts (fixed {xs} _) = xs
  roots (fixed _) p = p
  closed (fixed cs) = cs
  least (fixed _) base _ = base

  advance : (step : Step xs es) →
            Solution (consequence (Step.selected step) ∷ xs) (Step.rest step) → Solution xs es
  facts (advance step sol) = facts sol
  roots (advance step sol) p = roots sol (there p)
  closed (advance step sol) = reinsert (Step.remove step) (roots sol here) (closed sol)
  least (advance (fire r fs d can fresh) sol) base cs =
    least sol (λ where
      here → cs (member d) (λ ix → base (can ix))
      (there ix) → base ix) (λ ix → cs (restore d ix))

  loop : (fuel : ℕ) (xs : List A) (es : List Rule) → length es ≤ fuel → Solution xs es
  loop zero xs [] bound = fixed λ ()
  loop zero xs (_ ∷ _) ()
  loop (suc n) xs es bound with scan xs es
  ... | inl cs = fixed cs
  ... | inr step@(fire r fs d can fresh) = advance step (loop n (consequence r ∷ xs) fs
      (unrise (subst (_≤ suc n) (shortens d) bound)))

  solve : (xs : List A) (es : List Rule) → Solution xs es
  solve xs es = loop (length es) xs es (≤-refl _)

  reachable? : (xs : List A) (es : List Rule) (x : A) → Dec (At x (facts (solve xs es)))
  reachable? xs es x = at? eq x (facts (solve xs es))

  -- The proof of leastness gives both monotonicity and independence
  -- of scheduling (instantiate twice with the two rule enumerations).
  monotone : (left : Solution xs es) (right : Solution ys fs) →
             (∀ {a} → At a xs → At a ys) → (∀ {r} → At r es → At r fs) →
             ∀ {a} → At a (facts left) → At a (facts right)
  monotone left right seeds rules =
    least left (λ ix → roots right (seeds ix)) (λ ix → closed right (rules ix))

  unique : (left right : Solution xs es) → ∀ {a} → At a (facts left) → At a (facts right)
  unique left right = monotone left right (λ p → p) (λ p → p)

  -- If a payload is absent, an activated connection to it cannot have
  -- any demanding consumer, even if the consumer was visited first.
  unread : (sol : Solution xs es) → At r es → ¬ At (consequence r) (facts sol) →
           ¬ All (Contains (facts sol)) (conditions r)
  unread sol clause absent all = absent (closed sol clause all)

private
  open System nat?

  -- 0 is the entry. 1 activates a constructor. 2 reads its first field.
  -- 3 is the corresponding initializer. 4 and 5 are a dormant cycle.
  -- 6 executes a strict argument. Its payload 7 is never requested.
  graph : List Rule
  graph = ((1 ∷ 2 ∷ []) ⇒ 3) ∷
          ((4 ∷ []) ⇒ 5) ∷ ((5 ∷ []) ⇒ 4) ∷
          ((0 ∷ []) ⇒ 2) ∷ ((0 ∷ []) ⇒ 1) ∷ ((1 ∷ []) ⇒ 6) ∷
          ((1 ∷ 4 ∷ []) ⇒ 7) ∷ []

  reached : facts (solve (0 ∷ []) graph) ≡ (6 ∷ 3 ∷ 1 ∷ 2 ∷ 0 ∷ [])
  reached = refl

  detached : facts (solve (2 ∷ []) graph) ≡ (2 ∷ [])
  detached = refl

  explicit-export : At 7 (facts (solve (4 ∷ 0 ∷ []) graph))
  explicit-export = here
