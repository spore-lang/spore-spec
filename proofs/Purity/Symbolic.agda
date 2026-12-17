{-# OPTIONS --safe --without-K #-}

module Purity.Symbolic where

open import Foundation
open import Evidence.Decision using (nat?)
open import Purity.Lattice

-- Names have been resolved to distinct natural keys. Membership ignores
-- iteration order and repetitions, just as a finite set of keys does.
data Bound : Set where
  top : Bound
  vars : List ℕ → Bound

Env = ℕ → Purity

fold : Env → List ℕ → Purity
fold ρ [] = pure
fold ρ (i ∷ is) = ρ i ∨ fold ρ is

eval : Env → Bound → Purity
eval ρ top = runtime
eval ρ (vars xs) = fold ρ xs

join : Bound → Bound → Bound
join top _ = top
join (vars _) top = top
join (vars xs) (vars ys) = vars (xs ++ ys)

append : (ρ : Env) (xs ys : List ℕ) → fold ρ (xs ++ ys) ≡ fold ρ xs ∨ fold ρ ys
append ρ [] ys = refl
append ρ (x ∷ xs) ys =
  trans (cong (ρ x ∨_) (append ρ xs ys)) (sym (∨-assoc (ρ x) (fold ρ xs) (fold ρ ys)))

merge : (ρ : Env) (p q : Bound) → eval ρ (join p q) ≡ eval ρ p ∨ eval ρ q
merge ρ top q = refl
merge ρ (vars xs) top = sym (∨-runtime-right (fold ρ xs))
merge ρ (vars xs) (vars ys) = append ρ xs ys

data Expr : Set where
  constant : Purity → Expr
  parameter : ℕ → Expr
  both : Expr → Expr → Expr

meaning : Env → Expr → Purity
meaning ρ (constant p) = p
meaning ρ (parameter n) = ρ n
meaning ρ (both x y) = meaning ρ x ∨ meaning ρ y

normal : Expr → Bound
normal (constant pure) = vars []
normal (constant runtime) = top
normal (parameter i) = vars (i ∷ [])
normal (both p q) = join (normal p) (normal q)

normalize : (ρ : Env) (e : Expr) → eval ρ (normal e) ≡ meaning ρ e
normalize ρ (constant pure) = refl
normalize ρ (constant runtime) = refl
normalize ρ (parameter i) = ∨-pure-right (ρ i)
normalize ρ (both p q) = trans (merge ρ (normal p) (normal q))
                             (cong₂ _∨_ (normalize ρ p) (normalize ρ q))

-- The syntactic subset test is exact for arbitrary valuations.
infix 4 _⊆_ _⊨_
_⊆_ : Bound → Bound → Set
p ⊆ top = ⊤
top ⊆ vars _ = ⊥
vars xs ⊆ vars ys = ∀ {n} → At n xs → At n ys

_⊨_ : Bound → Bound → Set
p ⊨ q = (ρ : Env) → eval ρ p ≤ eval ρ q

member : (ρ : Env) {i : ℕ} {xs : List ℕ} → At i xs → ρ i ≤ fold ρ xs
member ρ {xs = x ∷ xs} here = ∨-left (ρ x) (fold ρ xs)
member ρ {xs = x ∷ xs} (there i) = ≤-trans (member ρ i) (∨-right (ρ x) (fold ρ xs))

bounded : (ρ : Env) (xs : List ℕ) (p : Purity) →
          (∀ {n} → At n xs → ρ n ≤ p) → fold ρ xs ≤ p
bounded ρ [] p inclusion = pure-bot
bounded ρ (x ∷ xs) p inclusion =
  ∨-lub (inclusion here) (bounded ρ xs p (λ w → inclusion (there w)))

sound : (p q : Bound) → p ⊆ q → p ⊨ q
sound p top ok ρ with eval ρ p
... | pure = pure-bot
... | runtime = runtime-top
sound top (vars ys) ()
sound (vars xs) (vars ys) ok ρ = bounded ρ xs (fold ρ ys) (λ w → member ρ (ok w))

contains : (n : ℕ) (xs : List ℕ) → Dec (At n xs)
contains n [] = no λ ()
contains n (x ∷ xs) with nat? n x
... | yes refl = yes here
... | no different with contains n xs
...   | yes hit = yes (there hit)
...   | no absent = no λ where
    here → different refl
    (there w) → absent w

-- Set exactly the keys admitted by the upper bound to Pure. Every
-- missing key goes to Runtime, giving a single separating valuation.
outside : List ℕ → Env
outside xs n with contains n xs
... | yes _ = pure
... | no _ = runtime

inside : {n : ℕ} {xs : List ℕ} → At n xs → outside xs n ≤ pure
inside {n} {xs} w with contains n xs
... | yes _ = pure-bot
... | no absent = abort (absent w)

recover : (xs : List ℕ) (n : ℕ) → outside xs n ≤ pure → At n xs
recover xs n low with contains n xs
... | yes w = w
... | no _ = abort (impossible low)
  where
  impossible : runtime ≤ pure → ⊥
  impossible ()

low : (xs : List ℕ) → fold (outside xs) xs ≤ pure
low xs = bounded (outside xs) xs pure inside

complete : (p q : Bound) → p ⊨ q → p ⊆ q
complete p top ok = tt
complete top (vars ys) ok with ≤-trans (ok (outside ys)) (low ys)
... | ()
complete (vars xs) (vars ys) ok {n} w =
  recover ys n (≤-trans (member (outside ys) w) (≤-trans (ok (outside ys)) (low ys)))

-- Once a parameter has actual lower bounds, their join is principal.
-- An entirely absent inference source is a separate elaboration error.
least : (ρ : Env) (p q : Bound) (r : Purity) →
        eval ρ p ≤ r → eval ρ q ≤ r → eval ρ (join p q) ≤ r
least ρ p q r left right rewrite merge ρ p q = ∨-lub left right
