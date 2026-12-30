{-# OPTIONS --safe --without-K #-}

module Inference.Structural where

open import Foundation
open import Evidence.Decision using (nat?)
open import Inference.Telescope nat? using (Code; ref; _∙_)
open import Arithmetic.Natural using (_<_; bottom; rise; ≤-trans; unrise; predecessor)
open import Inference.Comparison using (maximum; lower)

-- A whole weak-head computation is observed once, on entry to a
-- rigid node. Charge only when going on to compare its children.
data Rule : Set where
  original expanded non-growing : Rule

remaining : Rule → ℕ → ℕ
remaining original n = n
remaining expanded n = predecessor n
remaining non-growing zero = zero
remaining non-growing 1 = 1
remaining non-growing (suc (suc n)) = suc n

retained : ∀ n → 0 < remaining non-growing (suc n)
retained zero = rise bottom
retained (suc _) = rise bottom

-- The least input cost that guarantees this much child allowance.
-- Cost zero means one unit suffices. Keeping the last unit helps
-- precisely when the child can finish with that unit.
private
  charge : Rule → ℕ → ℕ
  charge original n = n
  charge expanded n = suc n
  charge non-growing zero = zero
  charge non-growing (suc n) = suc (suc n)

  paid : ∀ r {k n} → charge r k < n → k < remaining r n
  paid original p = p
  paid expanded p = unrise p
  paid non-growing {n = zero} ()
  paid non-growing {zero} {1} p = p
  paid non-growing {zero} {suc (suc _)} _ = rise bottom
  paid non-growing {suc _} {1} p = abort (impossible (unrise p))
    where
    impossible : ∀ {i} → i < 0 → ⊥
    impossible ()
  paid non-growing {suc _} {suc (suc _)} p = unrise p

data Head : Set where
  symbol : ℕ → Head
  node : Rule × Head → Rule × Head → Head

Trace = Rule × Head

leaf : ℕ → Trace
leaf i = original , symbol i

fork : Trace → Trace → Trace
fork x y = original , node x y

expose : Rule → Trace → Trace
expose r t = r , snd t

private
  read : Head → Code
  read (symbol i) = ref i
  read (node x y) = read (snd x) ∙ read (snd y)

value : Trace → Code
value = read ∘ snd

cost : Trace → ℕ
cost (_ , symbol _) = 0
cost (r , node x y) = charge r (maximum (cost x) (cost y))

-- Stopping is a separate outcome, never negative conversion evidence.
-- A live comparison reports which guard stopped. A fully evaluated
-- trace also proves the proposed sufficient bound was not met.
data Answer (A Stop : Set) : Set where
  same : A → Answer A Stop
  apart : ¬ A → Answer A Stop
  limited : Stop → Answer A Stop

Verdict : Set → Set → Set
Verdict A Covered = Answer A (¬ Covered)

private
  variable
    n m : ℕ
    A B P Q : Set

relabel : (A → B) → (B → A) → Answer A P → Answer B P
relabel f g (same x) = same (f x)
relabel f g (apart bad) = apart (bad ∘ g)
relabel f g (limited h) = limited h

resume : Answer A P → (P → Dec A) → Dec A
resume (same h) _ = yes h
resume (apart h) _ = no h
resume (limited s) retry = retry s

decided : P → Verdict A P → Dec A
decided p a = resume a (λ bad → abort (bad p))

Finished : Answer A P → Set
Finished (same _) = ⊤
Finished (apart _) = ⊤
Finished (limited _) = ⊥

finish : (a : Answer A P) → Finished a → Dec A
finish (same h) _ = yes h
finish (apart h) _ = no h
finish (limited _) ()

relabel-finished : ∀ (f : A → B) (g : B → A) (v : Answer A P) →
  Finished v → Finished (relabel f g v)
relabel-finished _ _ (same _) h = h
relabel-finished _ _ (apart _) h = h
relabel-finished _ _ (limited _) h = h

-- An unchanged side is a finite spine. Either spine alone suffices.
-- When the sides alternate, neither regains allowance from the other.
Covers : Trace → Trace → ℕ → ℕ → Set
Covers x y m n = (cost x < m) ⊎ (cost y < n)

private
  both : ∀ a b {l r x y} →
    Verdict (value l ≡ value x) (Covers l x (remaining a m) (remaining b n)) →
    Verdict (value r ≡ value y) (Covers r y (remaining a m) (remaining b n)) →
    Verdict (value l ∙ value r ≡ value x ∙ value y) (Covers (a , node l r) (b , node x y) m n)
  both _ _ (same p) (same q) = same (cong₂ _∙_ p q)
  both _ _ (apart bad) _ = apart (bad ∘ cong (λ { (x ∙ _) → x ; y → y }))
  both _ _ (same _) (apart bad) = apart (bad ∘ cong (λ { (_ ∙ x) → x ; y → y }))
  both a b {l} {r} {x} {y} (limited h) _ = limited λ where
    (inl p) → h (inl (≤-trans (rise (fst (lower (cost l) (cost r)))) (paid a p)))
    (inr p) → h (inr (≤-trans (rise (fst (lower (cost x) (cost y)))) (paid b p)))
  both a b {l} {r} {x} {y} (same _) (limited h) = limited λ where
    (inl p) → h (inl (≤-trans (rise (snd (lower (cost l) (cost r)))) (paid a p)))
    (inr p) → h (inr (≤-trans (rise (snd (lower (cost x) (cost y)))) (paid b p)))

-- Siblings start with the same allowance. No recursive call is
-- needed on a rigid mismatch. We omit the syntax-equality shortcut.
compare : ∀ x y m n → Verdict (value x ≡ value y) (Covers x y m n)
compare _ _ 0 0 = limited λ { (inl ()) ; (inr ()) }
compare (_ , symbol i) (_ , symbol j) _ _ with nat? i j
... | yes p = same (cong ref p)
... | no bad = apart (bad ∘ cong (λ { (ref x) → x ; _ → i }))
compare (_ , symbol _) (_ , node _ _) _ _ = apart λ ()
compare (_ , node _ _) (_ , symbol _) _ _ = apart λ ()
compare (a , node l r) (b , node x y) m n = both {m = m} {n = n} a b {l} {r} {x} {y}
  (compare l x (remaining a m) (remaining b n)) (compare r y (remaining a m) (remaining b n))

-- Reuse this elimination for every relation characterized by a trace
-- on either side. In particular the termination certificate need not
-- be a numeric measure, nor be compared for equality.
module Decision (x y : Trace) {A : Set}
    (sound : value x ≡ value y → A) (complete : A → value x ≡ value y) where
  enough = Covers x y
  bound = suc (maximum (cost x) (cost y))

  check : ∀ n → Verdict A (enough n n)
  check n = relabel sound complete (compare x y n n)

  decide : Dec A
  decide = decided (inl (rise (fst (lower (cost x) (cost y))))) (check bound)

-- The observer supplies a verdict, never a proof of conversion. The
-- eliminator on each branch recovers exactly what the verdict permits.
data Outcome : Set where
  equal distinct exhausted : Outcome

outcome : Answer A P → Outcome
outcome (same _) = equal
outcome (apart _) = distinct
outcome (limited _) = exhausted

accept : (v : Answer A P) → outcome v ≡ equal → A
accept (same p) _ = p
accept (apart _) ()
accept (limited _) ()

reject : (v : Answer A P) → outcome v ≡ distinct → ¬ A
reject (same _) ()
reject (apart p) _ = p
reject (limited _) ()

short : (v : Answer A P) → outcome v ≡ exhausted → P
short (same _) ()
short (apart _) ()
short (limited p) _ = p
