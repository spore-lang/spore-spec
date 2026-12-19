{-# OPTIONS --safe --without-K #-}

module Inference.Diagnostic where

open import Foundation
open import Inference.Unique
open import Evidence.Decision using (nat?)

-- Bound identities, not source names. A neutral call has not been shown
-- injective or constant. Projecting an arbitrary carrier never recovers
-- the whole structure.
data Normal : Set where
  variable-at : ℕ → Normal
  constant : Normal
  pair arrow : Normal → Normal → Normal
  projection neutral : Normal → Normal
  index : Normal → Normal

data Source : Set where absent blocked found : Source

merge : Source → Source → Source
merge found _ = found
merge _ found = found
merge blocked _ = blocked
merge _ blocked = blocked
merge absent absent = absent

pending : Source → Source
pending absent = absent
pending _ = blocked

source : ℕ → Normal → Source
source n (variable-at m) with nat? n m
... | yes _ = found
... | no _ = absent
source n constant = absent
source n (pair x y) = merge (source n x) (source n y)
source n (arrow x y) = merge (source n x) (source n y)
source n (projection _) = absent
source n (neutral e) = pending (source n e)
source n (index e) = source n e

data Family : Set where retain forget abstract-family : Family

reduce : Family → Normal → Normal
reduce retain x = index x
reduce forget _ = constant
reduce abstract-family x = neutral x

warn : Source → Bool
warn absent = true
warn blocked = false
warn found = false

retained : (n : ℕ) → source n (reduce retain (variable-at n)) ≡ found
retained n with nat? n n
... | yes _ = refl
... | no ne = abort (ne refl)

lost : (n : ℕ) → warn (source n (reduce forget (variable-at n))) ≡ true
lost _ = refl

unknown : (n : ℕ) → source n (reduce abstract-family (variable-at n)) ≡ blocked
unknown n with nat? n n
... | yes _ = refl
... | no ne = abort (ne refl)

-- Declarations arrive in reverse order. Only a reachable input may
-- contribute a new constraint for earlier binders.
scan : List (ℕ × Normal) → Normal → List Bool
scan [] seed = []
scan ((n , ty) ∷ xs) seed with source n seed
... | found = false ∷ scan xs (pair seed ty)
... | blocked = false ∷ scan xs (pair seed (neutral ty))
... | absent = true ∷ scan xs seed

entries : List (ℕ × Normal)
entries = (1 , variable-at 0) ∷ (0 , constant) ∷ []

propagate : scan entries (index (variable-at 1)) ≡ false ∷ false ∷ []
propagate = refl

disconnected : scan entries constant ≡ true ∷ true ∷ []
disconnected = refl

shadowed : scan entries (arrow (variable-at 2) (variable-at 2)) ≡ true ∷ true ∷ []
shadowed = refl

module Apply {i j k} {X : Set i} (eq : DecEq X)
             (P : X → Set j) (decide : (x : X) → Dec (P x))
             (Core : X → Set k) (build : (x : X) → P x → Core x) where
  open Search eq P decide

  data Argument : Set i where
    explicit : X → Argument
    omitted underscore : Argument

  local : List X → Argument → List X
  local xs (explicit x) = x ∷ []
  local xs omitted = xs
  local xs underscore = xs

  elaborate : (xs : List X) (arg : Argument) (x : X) →
              Completed (solve (local xs arg)) x → Core x
  elaborate xs arg x proof = build x (substituted proof)

  report : List (ℕ × Normal) → Normal → (xs : List X) → (a : Argument) →
           List Bool × Outcome (Fits (local xs a))
  report telescope domain xs a = scan telescope domain , solve (local xs a)

  independent : (t u : List (ℕ × Normal)) (e f : Normal) (xs : List X) (a : Argument) →
                snd (report t e xs a) ≡ snd (report u f xs a)
  independent t u e f xs a = refl

  omitted-slot : (xs : List X) (x : X) (p : Completed (solve xs) x) →
                 elaborate xs omitted x p ≡ elaborate xs underscore x p
  omitted-slot xs x p = refl

  supply : ∀ xs x → (v : P x) → Completed (solve (local xs (explicit x))) x
  supply xs x = supplied x
