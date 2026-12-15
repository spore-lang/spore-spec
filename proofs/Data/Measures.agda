{-# OPTIONS --safe --without-K #-}

module Data.Measures where

open import Foundation
open import Levels.Order using (total; weaken)
open import Arithmetic.Natural hiding (bounded)
open import Data.Matrix using (Row; nil; cons)
open import Data.WellFounded using (WF; Acc; below; Lex; first; later; lex; natural; module Measure)

private
  variable
    n d a b c e : ℕ

-- After replacing projections by their branch equations, an atom is
-- any remaining natural computation. Repeated occurrences share the
-- same value. No injectivity or arithmetic laws are assumed for atoms.
record Linear (n : ℕ) : Set where
  constructor form
  field
    constant : ℕ
    coefficients : Row ℕ n
open Linear public

dot : Row ℕ n → Row ℕ n → ℕ
dot nil nil = zero
dot (cons a u) (cons x ρ) = a * x + dot u ρ

eval : Linear n → Row ℕ n → ℕ
eval (form k u) ρ = k + dot u ρ

plus : a ≤ b → c ≤ e → a + c ≤ b + e
plus {b = b} {e = e} bottom q =
  ≤-trans q (subst (e ≤_) (+-comm e b) (below-sum e b))
plus (rise p) q = rise (plus p q)

times : (x : ℕ) → a ≤ b → a * x ≤ b * x
times x bottom = bottom
times x (rise p) = weaken x (times x p)

zeros : (n : ℕ) → Row ℕ n
zeros zero = nil
zeros (suc n) = cons 0 (zeros n)

mul-zero : (a : ℕ) → a * 0 ≡ 0
mul-zero zero = refl
mul-zero (suc a) = mul-zero a

at-zero : (u : Row ℕ n) → dot u (zeros n) ≡ 0
at-zero nil = refl
at-zero (cons x u) rewrite mul-zero x = at-zero u

-- A larger coefficient always has a separating assignment, large
-- enough to outweigh any specified constant difference.
bounded : (u v : Row ℕ n) → Set
bounded u v = ∀ ρ → dot u ρ ≤ dot v ρ

unbounded : (u v : Row ℕ n) → Set
unbounded {n} u v = ∀ k → Σ (Row ℕ n) λ ρ → k + dot v ρ ≤ dot u ρ

gap : (u v : Row ℕ n) → bounded u v ⊎ unbounded u v
gap nil nil = inl λ { nil → bottom }
gap (cons a u) (cons b v) with total a b
... | inr lt = inr λ k → cons k (zeros _) , greater k
  where
  greater : ∀ k → k + dot (cons b v) (cons k (zeros _)) ≤ dot (cons a u) (cons k (zeros _))
  greater k rewrite at-zero u | at-zero v | +-zero (a * k) | +-zero (b * k) =
    times k lt
... | inl le with gap u v
...   | inl small = inl λ { (cons x ρ) → plus (times x le) (small ρ) }
...   | inr large = inr extend
  where
  pad : ∀ k ρ → k + dot v ρ ≤ dot u ρ →
        k + dot (cons b v) (cons 0 ρ) ≤ dot (cons a u) (cons 0 ρ)
  pad k ρ h rewrite mul-zero a | mul-zero b = h
  extend : unbounded (cons a u) (cons b v)
  extend k with large k
  ... | ρ , h = cons 0 ρ , pad k ρ h

-- Failure supplies an explicit valuation. Thus the test is complete
-- for independent atoms, independent of any particular call history.
order : (p q : Linear n) →
        ((ρ : Row ℕ n) → eval p ρ ≤ eval q ρ) ⊎
        Σ (Row ℕ n) (λ ρ → eval q ρ < eval p ρ)
order {n} (form a u) (form b v) with total a b
... | inr lt = inr (zeros n , fails)
  where
  fails : b + dot v (zeros n) < a + dot u (zeros n)
  fails rewrite at-zero u | at-zero v | +-zero a | +-zero b = lt
... | inl le with gap u v
...   | inl h = inl λ ρ → plus le (h ρ)
...   | inr h with h (suc b)
...     | ρ , k = inr (ρ , ≤-trans k (plus {a = 0} {b = a} bottom (≤-refl (dot u ρ))))

inc : Linear n → Linear n
inc (form a u) = form (suc a) u

inc-law : (x : Linear n) (ρ : Row ℕ n) → eval (inc x) ρ ≡ suc (eval x ρ)
inc-law (form a u) ρ = refl


Rank : ℕ → Set
Rank zero = ⊤
Rank (suc d) = ℕ × Rank d

Below : (d : ℕ) → Rank d → Rank d → Set
Below zero _ _ = ⊥
Below (suc d) = Lex _<_ (Below d)

well-founded : (d : ℕ) → WF (Below d)
well-founded zero tt = below (λ _ ())
well-founded (suc d) = lex natural (well-founded d)

values : Row (Linear n) d → Row ℕ n → Rank d
values nil ρ = tt
values (cons p ps) ρ = eval p ρ , values ps ρ

-- A successful earlier decrease permits arbitrary later components.
-- A merely non-increasing prefix requires a certificate for the suffix.
-- Failure of this conservative lexicographic test is not a loop proof.
data Checked {n : ℕ} : {d : ℕ} → Row (Linear n) d → Row (Linear n) d → Set where
  now : ∀ {x y} {xs ys : Row (Linear n) d} →
        (∀ ρ → eval x ρ < eval y ρ) → Checked (cons x xs) (cons y ys)
  following : ∀ {x y} {xs ys : Row (Linear n) d} →
              (∀ ρ → eval x ρ ≤ eval y ρ) → Checked xs ys → Checked (cons x xs) (cons y ys)

certify : (xs ys : Row (Linear n) d) → Dec (Checked xs ys)
certify nil nil = no λ ()
certify (cons x xs) (cons y ys) with order (inc x) y
... | inl lt = yes (now (λ ρ → subst (_≤ eval y ρ) (inc-law x ρ) (lt ρ)))
... | inr (ρ , fail) with order x y
...   | inr (σ , growth) = no λ where
    (now h) → strict (≤-trans growth (≤-trans (≤-step (≤-refl (eval x σ))) (h σ)))
    (following h _) → strict (≤-trans growth (h σ))
...   | inl le with certify xs ys
...     | yes rest = yes (following le rest)
...     | no reject = no λ where
    (now h) → strict (≤-trans fail (subst (_≤ eval y ρ) (sym (inc-law x ρ)) (h ρ)))
    (following _ rest) → reject rest

descent : ∀ {xs ys : Row (Linear n) d} → Checked xs ys →
          (ρ : Row ℕ n) → Below d (values xs ρ) (values ys ρ)
descent (now h) ρ = first (h ρ)
descent (following h rest) ρ with compare (h ρ)
... | inl eq = prefix eq (descent rest ρ)
  where
  prefix : ∀ {d i j} {xs ys : Rank d} → i ≡ j → Below d xs ys → Below (suc d) (i , xs) (j , ys)
  prefix refl p = later p
... | inr lt = first lt

-- Link an arbitrary recursive group to these obligations. Each edge
-- identifies its real source and target ranks in its own branch context.
module Group {i r} {State : Set i} {Edge : State → State → Set r}
             {d : ℕ} (rank : State → Rank d) where
  record Witness (next current : State) : Set where
    field
      variables : ℕ
      valuation : Row ℕ variables
      target source : Row (Linear variables) d
      check : Checked target source
      call : values target valuation ≡ rank next
      branch : values source valuation ≡ rank current
  open Witness

  smaller : ∀ {x y} → Witness x y → Below d (rank x) (rank y)
  smaller w = subst₂ (Below d) (call w) (branch w) (descent (check w) (valuation w))
    where
    subst₂ : ∀ {A B : Set} (P : A → B → Set) {x x′ y y′} → x ≡ x′ → y ≡ y′ → P x y → P x′ y′
    subst₂ P refl refl p = p

  terminates : (∀ {x y} → Edge x y → Witness x y) → WF Edge
  terminates edges = Measure.sound rank (λ e → smaller (edges e)) (well-founded d)


-- Convert the arithmetic fragment to multiplicities. All other stable
-- subexpressions become leaves with a shared, checked interpretation.
_⊞_ : Row ℕ n → Row ℕ n → Row ℕ n
nil ⊞ nil = nil
cons a as ⊞ cons b bs = cons (a + b) (as ⊞ bs)

times-plus : (x y z : ℕ) → (x + y) * z ≡ x * z + y * z
times-plus zero y z = refl
times-plus (suc x) y z rewrite times-plus x y z = sym (+-assoc z (x * z) (y * z))

shuffle : (a b c d : ℕ) → (a + b) + (c + d) ≡ (a + c) + (b + d)
shuffle a b c d = trans (+-assoc a b (c + d))
                  (trans (cong (a +_) (+-swap b c d)) (sym (+-assoc a c (b + d))))

dot-plus : (u v ρ : Row ℕ n) → dot (u ⊞ v) ρ ≡ dot u ρ + dot v ρ
dot-plus nil nil nil = refl
dot-plus (cons a u) (cons b v) (cons x ρ) rewrite times-plus a b x | dot-plus u v ρ =
  shuffle (a * x) (b * x) (dot u ρ) (dot v ρ)

add : Linear n → Linear n → Linear n
add (form a u) (form b v) = form (a + b) (u ⊞ v)

add-law : (p q : Linear n) (ρ : Row ℕ n) → eval (add p q) ρ ≡ eval p ρ + eval q ρ
add-law (form a u) (form b v) ρ rewrite dot-plus u v ρ = shuffle a b (dot u ρ) (dot v ρ)

module Example where
  rest offset : Linear 2
  rest = form 0 (cons 1 (cons 0 nil))
  offset = form 0 (cons 0 (cons 1 nil))

  check-result : Dec (Checked (cons (add offset rest) nil) (cons (add (inc rest) offset) nil))
  check-result = certify _ _

  positive : ∀ {A : Set} → Dec A → Bool
  positive (yes _) = true
  positive (no _) = false

  removed : positive check-result ≡ true
  removed = refl

  transferred : positive (certify (cons (add (inc offset) rest) nil)
                                  (cons (add (inc rest) offset) nil)) ≡ false
  transferred = refl
