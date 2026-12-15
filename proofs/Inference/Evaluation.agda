{-# OPTIONS --safe --without-K #-}

module Inference.Evaluation where

open import Foundation
open import Inference.Principal

-- Extrinsic, call-by-value semantics. Closures hold precisely their
-- definition environment. The relation can be used on untyped programs;
-- in particular neither evaluation nor lookup assumes totality.
data Value : Set where
  numeral code constructed member-view : ℕ → Value
  constructor-value descriptor-value : Value
  closure : Term → List Value → Value
  tuple : Value → Value → Value

private
  variable
    A B : Type
    Γ : List Type
    i : ℕ
    t u f b : Term
    x y z : Value
    ρ σ : List Value

data Reads (x : Value) : ℕ → List Value → Set where
  this : Reads x 0 (x ∷ ρ)
  next : Reads x i ρ → Reads x (suc i) (y ∷ ρ)

infix 3 _⊩_⇓_
data _⊩_⇓_ (ρ : List Value) : Term → Value → Set where
  read : Reads x i ρ → ρ ⊩ var i ⇓ x
  number : ρ ⊩ literal i ⇓ numeral i
  universe-code : ρ ⊩ type-at i ⇓ code i
  family-value : ρ ⊩ F ⇓ constructor-value
  descriptor-of : ρ ⊩ named ⇓ descriptor-value
  at-fibre : ρ ⊩ apply-to i ⇓ constructed i
  at-view : ρ ⊩ applied-view i ⇓ member-view i
  close : ρ ⊩ abstract-over A t ⇓ closure t ρ
  components : ρ ⊩ t ⇓ x → ρ ⊩ u ⇓ y → ρ ⊩ pair t u ⇓ tuple x y
  project₁ : ρ ⊩ t ⇓ tuple x y → ρ ⊩ left t ⇓ x
  project₂ : ρ ⊩ t ⇓ tuple x y → ρ ⊩ right t ⇓ y
  invoke : ρ ⊩ f ⇓ closure b σ → ρ ⊩ t ⇓ x → (x ∷ σ) ⊩ b ⇓ y → ρ ⊩ call f t ⇓ y
  interpret : ρ ⊩ call (var i) t ⇓ x → ρ ⊩ via i t ⇓ x

-- Type-indexed logical predicate. A closure must return a related
-- result for *every* future related argument. The recursion is on the
-- arrow type, independently of the size of its eventual computation.
Realizes : Type → Value → Set
Realizes (universe (suc n)) (code k) = n ≡ k
Realizes (universe zero) (constructed _) = ⊤
Realizes family constructor-value = ⊤
Realizes descriptor descriptor-value = ⊤
Realizes (fibre i) (numeral n) = i ≡ n
Realizes (view i) (member-view n) = i ≡ n
Realizes (A ⊗ B) (tuple x y) = Realizes A x × Realizes B y
Realizes (A ⇾ B) (closure t ρ) =
  ∀ x → Realizes A x → Σ Value (λ y → ((x ∷ ρ) ⊩ t ⇓ y) × Realizes B y)
Realizes _ _ = ⊥

data Models : List Type → List Value → Set where
  empty : Models [] []
  extend : Realizes A x → Models Γ ρ → Models (A ∷ Γ) (x ∷ ρ)

find : Models Γ ρ → Lookup A i Γ → Σ Value (λ x → (Reads x i ρ) × Realizes A x)
find (extend x env) first = _ , this , x
find (extend x env) (later i) with find env i
... | v , r , p = v , next r , p

Returns : List Value → Term → Type → Set
Returns ρ t A = Σ Value λ x → (ρ ⊩ t ⇓ x) × Realizes A x

run : Returns ρ f (A ⇾ B) → Returns ρ t A → Returns ρ (call f t) B
run (closure b σ , ef , apply) (x , ex , a) with apply x a
... | y , ey , result = y , invoke ef ex ey , result
run (numeral _ , _ , ()) _
run (code _ , _ , ()) _
run (constructed _ , _ , ()) _
run (member-view _ , _ , ()) _
run (constructor-value , _ , ()) _
run (descriptor-value , _ , ()) _
run (tuple _ _ , _ , ()) _

split : Returns ρ t (A ⊗ B) → Returns ρ (left t) A × Returns ρ (right t) B
split (tuple x y , ev , l , r) = (x , project₁ ev , l) , (y , project₂ ev , r)
split (numeral _ , _ , ())
split (code _ , _ , ())
split (constructed _ , _ , ())
split (member-view _ , _ , ())
split (constructor-value , _ , ())
split (descriptor-value , _ , ())
split (closure _ _ , _ , ())

variable-value : Models Γ ρ → Lookup A i Γ → Returns ρ (var i) A
variable-value env i with find env i
... | v , r , p = v , read r , p

fundamental : Models Γ ρ → Γ ⊢ t ∶ A → Returns ρ t A
fundamental env (name i) = variable-value env i
fundamental env value = _ , number , refl
fundamental env level = _ , universe-code , refl
fundamental env constructor-at = _ , family-value , tt
fundamental env family-member = _ , descriptor-of , tt
fundamental env applied = _ , at-fibre , tt
fundamental env specialized = _ , at-view , refl
fundamental env (lam b) = _ , close , (λ x a → fundamental (extend a env) b)
fundamental env (product a b) with fundamental env a | fundamental env b
... | x , ex , px | y , ey , py = _ , components ex ey , (px , py)
fundamental env (first-of p) = fst (split (fundamental env p))
fundamental env (second-of p) = snd (split (fundamental env p))
fundamental env (app f t) = run (fundamental env f) (fundamental env t)
fundamental env (coerce i t) with run (variable-value env i) (fundamental env t)
... | x , ex , result = x , interpret ex , result

closed-total : [] ⊢ t ∶ A → Returns [] t A
closed-total = fundamental empty


reads-once : Reads x i ρ → Reads y i ρ → x ≡ y
reads-once this this = refl
reads-once (next p) (next q) = reads-once p q

unique : ρ ⊩ t ⇓ x → ρ ⊩ t ⇓ y → x ≡ y
unique (read p) (read q) = reads-once p q
unique number number = refl
unique universe-code universe-code = refl
unique family-value family-value = refl
unique descriptor-of descriptor-of = refl
unique at-fibre at-fibre = refl
unique at-view at-view = refl
unique close close = refl
unique (components p q) (components r s) = cong₂ tuple (unique p r) (unique q s)
unique (project₁ p) (project₁ q) with unique p q
... | refl = refl
unique (project₂ p) (project₂ q) with unique p q
... | refl = refl
unique (invoke f x b) (invoke g y c) with unique f g | unique x y
... | refl | refl = unique b c
unique (interpret p) (interpret q) = unique p q

-- The existence theorem and uniqueness give a property of *any*
-- independent evaluator derivation, not just the generated witness.
adequate : Models Γ ρ → Γ ⊢ t ∶ A → ρ ⊩ t ⇓ x → Realizes A x
adequate env p r with fundamental env p
... | value′ , trace , proof = subst (Realizes _) (unique trace r) proof

no-resizing : ¬ Realizes (universe zero) (code i)
no-resizing ()
