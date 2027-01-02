{-# OPTIONS --safe --without-K #-}

-- An open return block can be interpreted with any typed responses
-- to its recursive requests. Only the selected row runs. The caller
-- keeps its own environment when returning from each child.
module Inference.Program.BranchRun where

open import Foundation
open import Evidence.Decision using (Choice; miss; hit)
open import Inference.Program.Operands
open import Inference.Program.Branch
import Inference.Program.BranchMatch as Rows

private
  variable
    ℓ k : Level
    X : Set ℓ
    Y : Set k
    A L : Set
    b : Code A

-- Source labels and concrete data arguments live in L. Payloads may
-- live in any universe. Report a child even if no one opens the sum.
data Event (L : Set) (X : Set ℓ) : Set ℓ where
  enter : L → Event L X
  child : List X → Choice X → Event L X
  selected : ℕ → ℕ → Event L X
  bound-result : X → Event L X

Reply : Set → Set ℓ → Set ℓ
Reply L X = Choice X × List (Event L X)

push : List (Event L X) → Reply L X → Reply L X
push es (y , log) = y , es ++ log

turn : (X → Y) → Choice X → Choice Y
turn r miss = miss
turn r (hit x) = hit (r x)

-- Each occurrence gets the caller's substitution, followed by the
-- change written at that particular site. No state from a preceding
-- sibling leaks into this computation.
Frame : Set ℓ → Set ℓ
Frame = Fibre

Handlers : Set → Set ℓ → Code A → Set ℓ
Handlers L X b = ∀ {ts c} → Site ts c b → Frame X → Reply L X

State : Set ℓ → Set ℓ
State X = List X × List (Choice X)

empty : State X
empty = [] , []

bind : State X → X → State X
bind (ys , os) x = (ys ++ (x ∷ [])) , os

open-sum : State X → Choice X → State X
open-sum (ys , os) y = Rows.extend ys y , os

keep : Mode → State X → Choice X → State X
keep direct = open-sum
keep optional = λ { (ys , os) u → ys , (os ++ (u ∷ [])) }

choose-row : Bool → Choice X → ℕ
choose-row p y = Rows.pick (Rows.Decision.first-row (Rows.decide p y)) 0 1

select : ℕ → Bool → Choice X → Reply L X → Reply L X → Reply L X
select j p y l r with Rows.Decision.first-row (Rows.decide p y)
... | true = push (selected j 0 ∷ []) l
... | false = push (selected j 1 ∷ []) r

module Run {ℓ} {X : Set ℓ} (d : X) (s : Signature) (m : Mode) where
  target = goal d s
  advance = shift d

  read : Frame X → State X → Expr → X
  read (xs , f , _) (ys , _) = Eval.term d f (locals d xs ys)

  matched : Frame X → State X → Bool → Choice X → Expr → Expr → X
  matched a ρ p y l r = read a (open-sum ρ y) (Rows.pick (Rows.Decision.first-row (Rows.decide p y)) l r)

  run : ∀ {A L} (b : Code A) → Handlers L X b → Frame X → State X → Reply L X
  run (give t) _ a ρ = hit (read a ρ t) , []
  run nothing _ _ _ = miss , []
  run (give-sum j) _ _ ρ = get miss (snd ρ) j , []
  run (bind-from j _ p l r b) h a ρ =
    let y = get miss (snd ρ) j
        x = matched a ρ p y l r
    in push (selected j (choose-row p y) ∷ bound-result x ∷ []) (run b (λ i → h (joined i)) a (bind ρ x))
  run (define t b) h a ρ = run b (λ i → h (after i)) a (bind ρ (read a ρ t))
  run (request _ _ c b) h a ρ =
    let u = advance a c
        y , events = h this u
    in push (events ++ (child (target u) y ∷ []))
      (run b (λ i → h (next i)) a (keep m ρ y))
  run (inspect-from j _ p l r) h a ρ =
    let y = get miss (snd ρ) j
        σ = open-sum ρ y
    in select j p y (run l (λ i → h (first i)) a σ) (run r (λ i → h (second i)) a σ)

  -- Provenance does not affect the returned value. This weaker
  -- congruence lets us compare executions at different addresses,
  -- whose complete event streams should generally be different.
  Agrees : ∀ {A L} {t : Code A} → Handlers L X t → Handlers L X t → Set ℓ
  Agrees {t = t} h k = ∀ {ts c} (i : Site ts c t) a → fst (h i a) ≡ fst (k i a)

  agrees : ∀ {A L} (t : Code A) (h k : Handlers L X t) → Agrees {t = t} h k → ∀ a ρ →
    fst (run t h a ρ) ≡ fst (run t k a ρ)
  agrees (give _) _ _ _ _ _ = refl
  agrees (give-sum _) _ _ _ _ _ = refl
  agrees nothing _ _ _ _ _ = refl
  agrees (bind-from j _ p l r t) h k eq a ρ =
    agrees t (λ i → h (joined i)) (λ i → k (joined i)) (λ i → eq (joined i)) a
      (bind ρ (matched a ρ p (get miss (snd ρ) j) l r))
  agrees (define x t) h k eq a ρ =
    agrees t (λ i → h (after i)) (λ i → k (after i)) (λ i → eq (after i)) a (bind ρ (read a ρ x))
  agrees (request _ _ c t) h k eq a ρ rewrite eq this (advance a c) =
    agrees t (λ i → h (next i)) (λ i → k (next i)) (λ i → eq (next i)) a
      (keep m ρ (fst (k this (advance a c))))
  agrees (inspect-from j _ tag l r) h k eq a ρ with Rows.Decision.first-row (Rows.decide tag (get miss (snd ρ) j))
  ... | true = agrees l (λ i → h (first i)) (λ i → k (first i)) (λ i → eq (first i)) a
    (open-sum ρ (get miss (snd ρ) j))
  ... | false = agrees r (λ i → h (second i)) (λ i → k (second i)) (λ i → eq (second i)) a
    (open-sum ρ (get miss (snd ρ) j))
