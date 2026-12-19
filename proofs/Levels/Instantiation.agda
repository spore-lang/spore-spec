{-# OPTIONS --safe --without-K #-}

module Levels.Instantiation where

open import Foundation
open import Levels.Order
open import Levels.Decision
open import Levels.Formation using (shift; moved)
open import Evidence.Decision using (nat?)

-- A constraint for one shared unknown X has the form X + k ≃ u.
-- u is an arbitrary maximum of shifted rigid variables and constants.
-- Subtracting numerically at each valuation need not give a level
-- expression, e.g. max(0, x - 1). We instead lower each atom and prove
-- this candidate works whenever *any expression* could work.
infixl 6 _∸_
_∸_ : ℕ → ℕ → ℕ
n ∸ zero = n
zero ∸ suc k = zero
suc n ∸ suc k = n ∸ k

private
  variable
    i j k h : ℕ
    a b : Atom
    u v w : Normal

mono : (k : ℕ) → i ≤ j → i ∸ k ≤ j ∸ k
mono zero p = p
mono (suc k) bottom = bottom
mono (suc k) (rise p) = mono k p

back : (n k : ℕ) → (n + k) ∸ k ≡ n
back n zero = +-zero n
back n (suc k) rewrite +-suc n k = back n k

lower : ℕ → Atom → Atom
lower k (numeral n) = numeral (n ∸ k)
lower k (shifted x n) = shifted x (n ∸ k)

down : ℕ → Normal → Normal
down k (atom a) = atom (lower k a)
down k (join u v) = join (down k u) (down k v)

inverse : (k : ℕ) (u : Normal) → down k (shift u k) ≡ u
inverse k (atom (numeral n)) = cong (λ m → atom (numeral m)) (back n k)
inverse k (atom (shifted x n)) = cong (λ m → atom (shifted x m)) (back n k)
inverse k (join u v) = cong₂ join (inverse k u) (inverse k v)

-- The witness used by the full order decision also identifies an
-- atom of the right side which still dominates after lowering offsets.
atom-bound : ∀ {h a b} (k : ℕ) → eval b flat < h → eval a (probe a h) ≤ eval b (probe a h) →
             (ρ : Env) → eval (lower k a) ρ ≤ eval (lower k b) ρ
atom-bound {a = numeral n} {b = numeral m} k bound p ρ = mono k p
atom-bound {a = numeral n} {b = shifted y m} k bound p ρ =
  ≤-trans (mono k p) (offset (shifted y (m ∸ k)) ρ)
atom-bound {h} {a = shifted x i} {b = numeral m} k bound p ρ rewrite high x h =
  abort (strict (≤-trans bound (≤-trans (below-sum h i) p)))
atom-bound {h} {a = shifted x i} {b = shifted y j} k bound p ρ rewrite high x h with nat? x y
... | yes refl = weaken (ρ x) (mono k (cancel h p))
... | no ne = abort (strict (≤-trans bound (≤-trans (below-sum h i) p)))

one-bound : ∀ {h a} (k : ℕ) (v : Normal) → value v flat < h → eval a (probe a h) ≤ value v (probe a h) →
            (ρ : Env) → eval (lower k a) ρ ≤ value (down k v) ρ
one-bound {a = a} k (atom b) bound p = atom-bound {a = a} {b = b} k bound p
one-bound {h} {a} k (join u v) bound p with which {a = value u (probe a h)} {value v (probe a h)} p
... | inl q = λ ρ → ≤-trans (one-bound {a = a} k u (≤-trans (rise (l _ _)) bound) q ρ) (l _ _)
... | inr q = λ ρ → ≤-trans (one-bound {a = a} k v (≤-trans (rise (r _ _)) bound) q ρ) (r _ _)

monotone : (k : ℕ) (u v : Normal) → u ⊑ v → down k u ⊑ down k v
monotone k (atom a) v p =
  one-bound {h = suc (value v flat)} {a} k v (≤-refl _) (p (probe a (suc (value v flat))))
monotone k (join u w) v p ρ =
  lub (monotone k u v (λ γ → ≤-trans (l _ _) (p γ)) ρ)
      (monotone k w v (λ γ → ≤-trans (r _ _) (p γ)) ρ)

under : u ≐ v → u ⊑ v
under {u} e ρ = subst (value u ρ ≤_) (e ρ) (≤-refl _)

lower-equal : (k : ℕ) (u v : Normal) → u ≐ v → down k u ≐ down k v
lower-equal k u v e ρ = antisym
  (monotone k u v (under {u} {v} e) ρ)
  (monotone k v u (under {v} {u} (λ γ → sym (e γ))) ρ)

principal : (k : ℕ) (u v : Normal) → shift v k ≐ u → v ≐ down k u
principal k u v p ρ = trans (cong (λ t → value t ρ) (sym (inverse k v)))
  (lower-equal k (shift v k) u p ρ)

shift-equal : (k : ℕ) (u v : Normal) → u ≐ v → shift u k ≐ shift v k
shift-equal k u v p ρ =
  trans (moved u k ρ) (trans (cong (_+ k) (p ρ)) (sym (moved v k ρ)))

Equation = ℕ × Normal

Fits : Normal → List Equation → Set
Fits u [] = ⊤
Fits u ((k , v) ∷ es) = (shift u k ≐ v) × Fits u es

transport-solution : ∀ {u v} (es : List Equation) → u ≐ v → Fits u es → Fits v es
transport-solution [] e tt = tt
transport-solution {u} {v} ((k , w) ∷ es) e (p , ps) =
  (λ ρ → trans (sym (shift-equal k u v e ρ)) (p ρ)) , transport-solution es e ps

verify : (u : Normal) (es : List Equation) → Dec (Fits u es)
verify u [] = yes tt
verify u ((k , v) ∷ es) with equal? (shift u k) v | verify u es
... | yes p | yes ps = yes (p , ps)
... | no ne | _ = no λ s → ne (fst s)
... | _ | no ne = no λ s → ne (snd s)

-- A free formal can be generalized. The same status at a use site
-- requires an explicit level argument. No default level is selected.
data Result (es : List Equation) : Set where
  free : ((v : Normal) → Fits v es) → Result es
  unique : (u : Normal) → Fits u es → ((v : Normal) → Fits v es → v ≐ u) → Result es
  conflict : ((v : Normal) → ¬ Fits v es) → Result es

solve : (es : List Equation) → Result es
solve [] = free λ _ → tt
solve es@((k , u) ∷ rest) with verify (down k u) es
... | yes p = unique (down k u) p λ v sol → principal k u v (fst sol)
... | no ne = conflict λ v sol →
  ne (transport-solution es (principal k u v (fst sol)) sol)

-- The order of the constraints is immaterial, even though the head
-- drives candidate construction.
all : ∀ {u es k v} → Fits u es → At (k , v) es → shift u k ≐ v
all (p , _) here = p
all (_ , ps) (there ix) = all ps ix

reorder : ∀ {u es} (fs : List Equation) → (∀ {e} → At e fs → At e es) → Fits u es → Fits u fs
reorder [] sub p = tt
reorder ((k , v) ∷ fs) sub p = all p (sub here) , reorder fs (λ ix → sub (there ix)) p

-- Explicitly requiring the same binder at two different levels is
-- contradictory, even when each position on its own has a solution.
constant : ℕ → Normal
constant n = atom (numeral n)

noncumulative : (u : Normal) → ¬ Fits u ((0 , constant 0) ∷ (0 , constant 1) ∷ [])
noncumulative u (p , q , tt) with trans (sym (p flat)) (q flat)
... | ()

-- The tempting truncated answer to X + 1 = max(1, x) fails. The
-- symbolic equation has no solution, despite a numeric predecessor
-- existing independently at every valuation.
capped : Normal
capped = join (constant 1) (atom (shifted 0 0))

cannot-truncate : (u : Normal) → ¬ (shift u 1 ≐ capped)
cannot-truncate u p with trans (sym (shift-equal 1 u (down 1 capped)
  (principal 1 capped u p) (λ _ → 2))) (p (λ _ → 2))
... | ()
