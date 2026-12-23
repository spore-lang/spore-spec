{-# OPTIONS --safe --without-K #-}

module Erasure.Guarded where

open import Foundation
open import Evidence.Decision using (Choice; hit; miss)
open import Task.Tree
open import Task.Resumption using (Handler; module Execution)
open import Erasure.Layout

private
  variable
    i j k ℓ : Level
    Γ : Layout i j
    S : Signature
    A : Set k
    B : Set ℓ

-- A pattern or guard can bind a runtime value or supply only evidence.
-- In either case only the successful suffix sees the binding.
data Arm (S : Signature) (A : Set k) : ∀ {i j} → Layout i j → Setω where
  body : Expr Γ S A → Arm S A Γ
  bind : Expr Γ S (Choice B) → Arm S A (retain Γ B) → Arm S A Γ
  guard : Expr Γ S (Choice B) → Arm S A (erase Γ B) → Arm S A Γ

infixr 4 _orElse_
data Rows (S : Signature) (A : Set k) (Γ : Layout i j) : Setω where
  fallback : Expr Γ S A → Rows S A Γ
  _orElse_ : Arm S A Γ → Rows S A Γ → Rows S A Γ

decide : B → (A → B) → Choice A → B
decide on-miss on-hit miss = on-miss
decide on-miss on-hit (hit x) = on-hit x

-- The source returns a suspended body or a miss *after* the tests.
probe : Arm S A Γ → Full Γ → Tree S (Choice (Tree S A))
probe (body e) ρ = done (hit (meaning e ρ))
probe (bind e arm) ρ = meaning e ρ >>= decide (done miss) (λ b → probe arm (ρ , b))
probe (guard e arm) ρ = meaning e ρ >>= decide (done miss) (λ b → probe arm (ρ , b))

select : Rows S A Γ → Full Γ → Tree S A
select (fallback e) ρ = meaning e ρ
select (arm orElse rest) ρ = probe arm ρ >>= decide (select rest ρ) id

-- The target jumps directly to the next arm on any miss. The jump
-- destination closes over the original compact layout, not the locals.
branch : Arm S A Γ → Kept Γ → Tree S (Result A) → Tree S (Result A)
branch (body e) σ next = compile e σ
branch (bind e arm) σ next =
  compile e σ >>= continue (decide next (λ b → branch arm (σ , b) next))
branch (guard e arm) σ next =
  compile e σ >>= continue (decide next (λ _ → branch arm σ next))

lower : Rows S A Γ → Kept Γ → Tree S (Result A)
lower (fallback e) σ = compile e σ
lower (arm orElse rest) σ = branch arm σ (lower rest σ)

-- A miss takes the original failure continuation, but only *after*
-- all the requests that led to that miss, for every possible reply.
private
  attempt : {x : Tree S (Choice B)} {y : Tree S (Result (Choice B))}
            {rest : Tree S A} {next : Tree S (Result A)}
            (f : B → Tree S (Choice (Tree S A))) (g : B → Tree S (Result A)) →
            Rel Valid x y → Rel Valid rest next →
            (∀ b → Rel Valid (f b >>= decide rest id) (g b)) →
            Rel Valid ((x >>= decide (done miss) f) >>= decide rest id)
                      (y >>= continue (decide next g))
  attempt f g (result {miss} refl) p k = p
  attempt f g (result {hit b} refl) p k = k b
  attempt f g (step q h) p k = step q λ r → attempt f g (h r) p k

arm-valid : (arm : Arm S A Γ) (ρ : Full Γ) {rest : Tree S A} {next : Tree S (Result A)} →
            Rel Valid rest next →
            Rel Valid (probe arm ρ >>= decide rest id) (branch arm (compact Γ ρ) next)
arm-valid (body e) ρ p = simulate e ρ
arm-valid {Γ = Γ} (bind e arm) ρ {next = next} p =
  attempt (λ b → probe arm (ρ , b)) (λ b → branch arm (compact Γ ρ , b) next)
          (simulate e ρ) p λ b → arm-valid arm (ρ , b) p
arm-valid {Γ = Γ} (guard e arm) ρ {next = next} p =
  attempt (λ b → probe arm (ρ , b)) (λ _ → branch arm (compact Γ ρ) next)
          (simulate e ρ) p λ b → arm-valid arm (ρ , b) p

rows-valid : (rows : Rows S A Γ) (ρ : Full Γ) →
             Rel Valid (select rows ρ) (lower rows (compact Γ ρ))
rows-valid (fallback e) ρ = simulate e ρ
rows-valid (arm orElse rest) ρ = arm-valid arm ρ (rows-valid rest ρ)

source : Expr Γ S B → Rows S A (retain Γ B) → Full Γ → Tree S A
source input rows ρ = meaning input ρ >>= λ x → select rows (ρ , x)

target : Expr Γ S B → Rows S A (retain Γ B) → Kept Γ → Tree S (Result A)
target input rows σ = compile input σ >>= continue (λ x → lower rows (σ , x))

preserves : (input : Expr Γ S B) (rows : Rows S A (retain Γ B)) (ρ : Full Γ) →
            Rel Valid (source input rows ρ) (target input rows (compact Γ ρ))
preserves {Γ = Γ} input rows ρ =
  bind-valid (λ x → select rows (ρ , x)) (λ x → lower rows (compact Γ ρ , x))
             (simulate input ρ) λ x → rows-valid rows (ρ , x)

-- A stateful handler can give different replies to repeated requests.
-- The same handler starts in the same state; keys and pause counts may differ.
module Runs {S : Signature} (State A : Set) (handle : Handler S State) where
  open Execution S State (Result A) handle

  blocking-valid : ∀ {x : Tree S A} {y} → Rel Valid x y → (s : State) →
                   blocking (lift x) s ≡ blocking y s
  blocking-valid (result refl) s = refl
  blocking-valid (step q p) s with handle q s
  ... | r , s′ = cong (prepend (issued q) ∘ prepend (received q r)) (blocking-valid (p r) s′)

  same-outcome : (input : Expr Γ S B) (rows : Rows S A (retain Γ B)) (ρ : Full Γ)
                 {s : State} {a b : Key} {u v : Outcome} →
                 Finishes (active a (lift (source input rows ρ)) s) u →
                 Finishes (active b (target input rows (compact Γ ρ)) s) v → u ≡ v
  same-outcome input rows ρ {s} before after =
    trans (sym (sound before)) (trans (blocking-valid (preserves input rows ρ) s) (sound after))

module Retry where
  events : Signature
  events = signature ℕ (λ _ → Bool)

  read : ℕ → Expr Γ events Bool
  read n = apply (constant n) (request events)

  matches : Bool → Tree events (Choice ⊤)
  matches true = done (hit tt)
  matches false = done miss

  rows : Rows events Bool (retain empty Bool)
  rows = bind (apply (variable′ newest) (λ { false → done (hit 2) ; true → done miss }))
              (body (apply (variable′ newest) (request events))) orElse
         guard (apply (read 3) matches)
               (guard (strict (read 4) (apply (read 5) matches)) (body (constant false))) orElse
         fallback (variable′ newest)

  -- Request 1 is never repeated. A failed 3 skips 4 and 5. On success
  -- 4 must run before 5 even though its answer is erased.
  expected : Tree events (Result Bool)
  expected = ask 1 λ where
    false → ask 2 (λ b → done (ok b))
    true → ask 3 λ where
      false → done (ok true)
      true → ask 4 λ _ → ask 5 λ where
        false → done (ok true)
        true → done (ok false)

  trace : target (read 1) rows tt ≈ expected
  trace = step 1 λ where
    false → step 2 λ _ → result refl
    true → step 3 λ where
      false → result refl
      true → step 4 λ _ → step 5 λ { false → result refl ; true → result refl }
