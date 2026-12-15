{-# OPTIONS --safe --without-K #-}

module Levels.Decision where

open import Foundation
open import Levels.Order
open import Evidence.Decision using (nat?)

-- A finite maximum of constants and shifted variables. No bound on
-- offsets or the number of variables occurs in the semantics.
data Atom : Set where
  numeral : ℕ → Atom
  shifted : ℕ → ℕ → Atom

data Normal : Set where
  atom : Atom → Normal
  join : Normal → Normal → Normal

Env = ℕ → ℕ

eval : Atom → Env → ℕ
eval (numeral n) ρ = n
eval (shifted x k) ρ = ρ x + k

value : Normal → Env → ℕ
value (atom a) ρ = eval a ρ
value (join u v) ρ = value u ρ ∨ value v ρ

flat : Env
flat _ = 0

peak : ℕ → ℕ → Env
peak x h y with nat? x y
... | yes _ = h
... | no _ = 0

high : (x h : ℕ) → peak x h x ≡ h
high x h with nat? x x
... | yes _ = refl
... | no f = abort (f refl)

-- A single distinguishing valuation per left-hand atom suffices. For
-- x+k, give x a value larger than every offset of the entire right
-- side. Only a matching x+j can dominate the resulting value.
probe : Atom → ℕ → Env
probe (numeral _) h = flat
probe (shifted x _) h = peak x h

offset : (a : Atom) (ρ : Env) → eval a flat ≤ eval a ρ
offset (numeral n) ρ = ≤-refl n
offset (shifted x k) ρ = subst (k ≤_) (+-comm k (ρ x)) (below-sum k _)

private
  variable
    h k : ℕ
    a b : Atom
    u v w : Normal

reflect-atom : ∀ {h a b} → eval b flat < h → eval a (probe a h) ≤ eval b (probe a h) →
               (ρ : Env) → eval a ρ ≤ eval b ρ
reflect-atom {a = numeral n} {b} bound p ρ = ≤-trans p (offset b ρ)
reflect-atom {h} {a = shifted x k} {numeral n} bound p ρ rewrite high x h =
  abort (strict (≤-trans bound (≤-trans (below-sum h k) p)))
reflect-atom {h} {a = shifted x k} {shifted y j} bound p ρ rewrite high x h with nat? x y
... | yes refl = weaken (ρ x) (cancel h p)
... | no ne = abort (strict (≤-trans bound (≤-trans (below-sum h k) p)))

reflect : ∀ {h a} → (v : Normal) → value v flat < h → eval a (probe a h) ≤ value v (probe a h) →
          (ρ : Env) → eval a ρ ≤ value v ρ
reflect {a = a} (atom b) bound p = reflect-atom {a = a} {b = b} bound p
reflect {h} {a} (join u v) bound p with which {a = value u (probe a h)} {value v (probe a h)} p
... | inl q = λ ρ → ≤-trans (reflect {a = a} u (≤-trans (rise (l _ _)) bound) q ρ) (l _ _)
... | inr q = λ ρ → ≤-trans (reflect {a = a} v (≤-trans (rise (r _ _)) bound) q ρ) (r _ _)

infix 4 _⊑_ _≐_
_⊑_ : Normal → Normal → Set
u ⊑ v = (ρ : Env) → value u ρ ≤ value v ρ

_≐_ : Normal → Normal → Set
u ≐ v = (ρ : Env) → value u ρ ≡ value v ρ

Counter : Normal → Normal → Set
Counter u v = Σ Env λ ρ → value v ρ < value u ρ

decide : (u v : Normal) → (u ⊑ v) ⊎ Counter u v
decide (atom a) v with total (eval a (probe a (suc (value v flat)))) (value v (probe a (suc (value v flat))))
... | inr ne = inr (probe a (suc (value v flat)) , ne)
... | inl p = inl (reflect {h = suc (value v flat)} {a = a} v (≤-refl _) p)
decide (join u w) v with decide u v | decide w v
... | inl p | inl q = inl λ ρ → lub (p ρ) (q ρ)
... | inr (ρ , p) | _ = inr (ρ , ≤-trans p (l _ _))
... | _ | inr (ρ , q) = inr (ρ , ≤-trans q (r _ _))

different : Counter u v → ¬ (u ≐ v)
different (ρ , p) eq = strict (subst (_ <_) (eq ρ) p)

equal? : (u v : Normal) → Dec (u ≐ v)
equal? u v with decide u v | decide v u
... | inl p | inl q = yes λ ρ → antisym (p ρ) (q ρ)
... | inr c | _ = no (different {u} {v} c)
... | _ | inr c = no λ e → different {v} {u} c (λ ρ → sym (e ρ))
