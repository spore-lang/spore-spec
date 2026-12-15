{-# OPTIONS --safe --without-K #-}

open import Effects.Tree

-- A source closure may retain a proof even if no target slot exists for
-- it. At function types the simulation quantifies over future invocations,
-- including invocations made by a separately compiled client.
module Erasure.Closure (S : Signature) where

open import Foundation

infixr 6 _⊗_
infixr 5 _⇒_
data Ty : Set₁ where
  atom  : Set → Ty
  _⊗_   : Ty → Ty → Ty
  _⇒_   : Ty → Ty → Ty
  ghost : Ty → Ty

data Mode : Set where
  full thin : Mode

Val : Mode → Ty → Set
Val m (atom A) = A
Val m (A ⊗ B) = Val m A × Val m B
Val m (A ⇒ B) = Val m A → Tree S (Val m B)
Val full (ghost A) = Val full A
Val thin (ghost A) = ⊤

Agree : (A : Ty) → Val full A → Val thin A → Set
Agree (atom A) x y = x ≡ y
Agree (A ⊗ B) x y = Agree A (fst x) (fst y) × Agree B (snd x) (snd y)
Agree (A ⇒ B) f g = ∀ {x y} → Agree A x y → Rel (Agree B) (f x) (g y)
Agree (ghost A) _ _ = ⊤

private
  variable
    A B C X : Ty
    m : Mode

-- Products suffice for closure frames, independent fields and parent
-- projections. A wiring diagram never offers a projection out of ghost.
data Wiring : Ty → Ty → Set₁ where
  input : Wiring A A
  first : Wiring A B → Wiring (A ⊗ C) B
  second : Wiring C B → Wiring (A ⊗ C) B
  split : Wiring A B → Wiring A C → Wiring A (B ⊗ C)
  discard : Wiring A (ghost A)

wire : Wiring A B → Val m A → Val m B
wire input x = x
wire (first p) x = wire p (fst x)
wire (second p) x = wire p (snd x)
wire (split p q) x = wire p x , wire q x
wire {m = full} discard x = x
wire {m = thin} discard _ = tt

compatible : (p : Wiring A B) {x : Val full A} {y : Val thin A} →
             Agree A x y → Agree B (wire p x) (wire p y)
compatible input r = r
compatible (first p) (r , _) = compatible p r
compatible (second p) (_ , r) = compatible p r
compatible (split p q) r = compatible p r , compatible q r
compatible discard _ = tt

module Code (V : Set) (type : V → Ty) where
  Source : Set
  Source = (v : V) → Val full (type v)

  Target : (V → Set) → Set
  Target D = (v : V) → D v → Val thin (type v)

  -- A pure logical computation is free to inspect *every* source slot.
  -- Strict actions whose eventual value is erased use sequence followed
  -- by discard. They cannot use the logical constructor.
  data Expr : Ty → Ty → Set₁ where
    local : Wiring X A → Expr X A
    global : (v : V) → Expr X (type v)
    logical : (Source → Val full X → Val full A) → Expr X (ghost A)
    external : ∀ {P Q : Set} → (P → Tree S Q) → Expr (atom P) (atom Q)
    sequence : Expr X A → Expr (X ⊗ A) B → Expr X B
    frame : Wiring X A → Expr A B → Expr X B
    choose : Expr X A → Expr X A → Expr (X ⊗ atom Bool) A
    close : Expr (X ⊗ A) B → Expr X (A ⇒ B)
    enter : Expr ((A ⇒ B) ⊗ A) B

  data Inputs : Set where
    none : Inputs
    at : V → Inputs
    both : Inputs → Inputs → Inputs

  reads : Expr X A → Inputs
  reads (local _) = none
  reads (global v) = at v
  reads (logical _) = none
  reads (external _) = none
  reads (sequence u v) = both (reads u) (reads v)
  reads (frame _ t) = reads t
  reads (choose l r) = both (reads l) (reads r)
  reads (close body) = reads body
  reads enter = none

  Needs : Inputs → V → Set
  Needs none v = ⊥
  Needs (at u) v = u ≡ v
  Needs (both l r) v = Needs l v ⊎ Needs r v

  Covered : (V → Set) → Inputs → Set
  Covered D deps = ∀ {v} → Needs deps v → D v

  private
    variable
      D : V → Set

  left : ∀ {l r} → Covered D (both l r) → Covered D l
  left cover n = cover (inl n)

  right : ∀ {l r} → Covered D (both l r) → Covered D r
  right cover n = cover (inr n)

  eval : Source → Expr X A → Val full X → Tree S (Val full A)
  eval ρ (local p) x = done (wire p x)
  eval ρ (global v) x = done (ρ v)
  eval ρ (logical f) x = done (f ρ x)
  eval ρ (external f) x = f x
  eval ρ (sequence u v) x = eval ρ u x >>= λ a → eval ρ v (x , a)
  eval ρ (frame p t) x = eval ρ t (wire p x)
  eval ρ (choose l r) (x , true) = eval ρ l x
  eval ρ (choose l r) (x , false) = eval ρ r x
  eval ρ (close body) x = done (λ a → eval ρ body (x , a))
  eval ρ enter (f , a) = f a

  -- Even the code under an uncalled lambda must pass its coverage check.
  compile : Target D → (t : Expr X A) → Covered D (reads t) →
            Val thin X → Tree S (Val thin A)
  compile σ (local p) h x = done (wire p x)
  compile σ (global v) h x = done (σ v (h refl))
  compile σ (logical _) h x = done tt
  compile σ (external f) h x = f x
  compile σ (sequence u v) h x =
    compile σ u (left h) x >>= λ a → compile σ v (right h) (x , a)
  compile σ (frame p t) h x = compile σ t h (wire p x)
  compile σ (choose l r) h (x , true) = compile σ l (left h) x
  compile σ (choose l r) h (x , false) = compile σ r (right h) x
  compile σ (close body) h x = done (λ a → compile σ body h (x , a))
  compile σ enter h (f , a) = f a

  Matches : Source → Target D → Set
  Matches {D} ρ σ = (v : V) → (p : D v) → Agree (type v) (ρ v) (σ v p)

  module Simulation {D : V → Set} (ρ : Source) (σ : Target D) (ok : Matches ρ σ) where
    related : (t : Expr X A) (h : Covered D (reads t))
              {x : Val full X} {y : Val thin X} → Agree X x y →
              Rel (Agree A) (eval ρ t x) (compile σ t h y)
    related (local p) h r = result (compatible p r)
    related (global v) h r = result (ok v (h refl))
    related (logical _) h r = result tt
    related (external f) h {x} refl = same (f x)
    related (sequence u v) h {x} {y} r =
      bind-rel {f = λ a → eval ρ v (x , a)}
               {g = λ b → compile σ v (right h) (y , b)}
               (related u (left h) r) λ p → related v (right h) (r , p)
    related (frame p t) h r = related t h (compatible p r)
    related (choose l r) h {x , true} (p , refl) = related l (left h) p
    related (choose l r) h {x , false} (p , refl) = related r (right h) p
    related (close body) h r = result λ p → related body h (r , p)
    related enter h (f , a) = f a
