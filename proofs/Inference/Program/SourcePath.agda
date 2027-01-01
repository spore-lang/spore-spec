{-# OPTIONS --safe --without-K #-}

-- A return position is determined even when two rows contain
-- identical expressions and bind identical values. Keep the source
-- location through the same probes and retries as the machine.
open import Inference.Program.Syntax

module Inference.Program.SourcePath {Name : Set} (D : Language.Program Name) where

open import Foundation
open import Evidence.Decision using (hit-injective)
open Language Name
open import Inference.Program.Returns Name using (Label; Shape; terminal; binding; split; Branches; row)
open import Inference.Program.Match Name using (probe; Result; failed; found; blocked; module Change)
open import Inference.Program.Machine D
open import Inference.Program.Telescope D using (Prefix)
import Inference.Program.Substitution D as S

-- A retry stores the *outer* environment and the next row number.
data Pending : Set where
  next : ∀ {bs} → List ℕ → ℕ → Branches bs → Value → Env → Pending

data Cursor : Set where
  body-at : ∀ {t} → List ℕ → Shape t → Env → Cursor
  rows-at : Pending → Cursor
  tests-at : ∀ {t} → List ℕ → Shape t → Pending → Tests → Env → Cursor

private
  resume : Pending → Retry
  resume (next {bs} _ i _ v ρ) = retry v ρ i bs

job-of : Cursor → Job
job-of (body-at {t} _ _ ρ) = run t ρ
job-of (rows-at r) = select (resume r)
job-of (tests-at {t} _ _ r gs ρ) = guards (resume r) gs t ρ

decide : ∀ {t} → List ℕ → Shape t → Pending → Tests → Env → Result → Choice Cursor
decide path s r gs ρ (found xs) = hit (tests-at path s r gs (xs ++ ρ))
decide path s r gs ρ failed = hit (rows-at r)
decide path s r gs ρ blocked = miss

private
  variable
    x t : Term
    p : Pattern
    gs : Tests
    bs : Rows
    s : Shape t
    ss : Branches bs
    path : List ℕ
    i : ℕ
    r : Pending
    v : Value
    ρ ξ : Env
    c d e : Cursor
    a b : Label

data Step : Cursor → Cursor → Set where
  let-step : Runs (run x ρ) v →
    Step (body-at path (binding {x = x} s) ρ) (body-at path s (v ∷ ρ))
  match-step : Runs (run x ρ) v →
    Step (body-at path (split {x = x} ss) ρ) (rows-at (next path 0 ss v ρ))
  try-step : decide (path ++ (i ∷ [])) s (next path (suc i) ss v ρ) gs ρ (probe p v) ≡ hit d →
    Step (rows-at (next path i (row {p = p} {gs = gs} s ss) v ρ)) d
  guard-step : Runs (run x ρ) v → decide path s r gs ρ (probe p v) ≡ hit d →
    Step (tests-at path s r (check p x gs) ρ) d
  commit-step : Step (tests-at path s r done ρ) (body-at path s ρ)

data Reaches : Cursor → Label → Env → Set where
  at-site : ∀ {u} → Reaches (body-at {t} path (terminal u) ρ) (path , u , t) ρ
  via : Step c d → Reaches d a ξ → Reaches c a ξ

private
  branch-step : ∀ {path} {s : Shape t} {r gs ρ u} k → decide path s r gs ρ u ≡ hit d →
    branch (resume r) gs t ρ k u ≡ hit (job-of d ▷ k)
  branch-step {u = found _} _ refl = refl
  branch-step {u = failed} _ refl = refl

enter : Step c d → Prefix (job-of c) (job-of d)
enter (let-step h) k z = move refl (h _ (move refl z))
enter (match-step h) k z = move refl (h _ (move refl z))
enter (try-step h) k z = move (branch-step k h) z
enter (guard-step h u) k z = move refl (h _ (move (branch-step k u) z))
enter commit-step k z = move refl z

private
  single : Step c d → Step c e → d ≡ e
  single (let-step p) (let-step q) rewrite unique (complete p) (complete q) = refl
  single (match-step p) (match-step q) rewrite unique (complete p) (complete q) = refl
  single (try-step p) (try-step q) = hit-injective (trans (sym p) q)
  single (guard-step p h) (guard-step q k) rewrite unique (complete p) (complete q) =
    hit-injective (trans (sym h) k)
  single commit-step commit-step = refl

enters : Reaches c a ξ → Prefix (job-of c) (run (snd (snd a)) ξ)
enters at-site _ h = h
enters (via p q) k h = enter p k (enters q k h)

determined : Reaches c a ρ → Reaches c b ξ → (a ≡ b) × (ρ ≡ ξ)
determined at-site at-site = refl , refl
determined at-site (via () _)
determined (via () _) at-site
determined (via p h) (via q k) with single p q
... | refl = determined h k

module Later (σ : ℕ → Value) where
  open S σ using (env; val; replay)
  open Change σ using (Stable; stable; append)

  private
    retry′ : Pending → Pending
    retry′ (next path i ss v ρ) = next path i ss (val v) (env ρ)

  change : Cursor → Cursor
  change (body-at path s ρ) = body-at path s (env ρ)
  change (rows-at r) = rows-at (retry′ r)
  change (tests-at path s r gs ρ) = tests-at path s (retry′ r) gs (env ρ)

  private
    decide′ : ∀ {path} {s : Shape t} {r gs ρ u w} → Stable u w → decide path s r gs ρ u ≡ hit d →
      decide path s (retry′ r) gs (env ρ) w ≡ hit (change d)
    decide′ {ρ = ρ} {u = found xs} refl refl rewrite append xs ρ = refl
    decide′ {u = failed} refl refl = refl

    replay-step : Step c d → Step (change c) (change d)
    replay-step (let-step h) = let-step (replay (complete h))
    replay-step (match-step h) = match-step (replay (complete h))
    replay-step (try-step {v = v} {p = p} u) = try-step (decide′ (stable p v) u)
    replay-step (guard-step {v = v} {p = p} h u) =
      guard-step (replay (complete h)) (decide′ (stable p v) u)
    replay-step commit-step = commit-step

  replay-path : Reaches c a ρ → Reaches (change c) a (env ρ)
  replay-path at-site = at-site
  replay-path (via p h) = via (replay-step p) (replay-path h)
