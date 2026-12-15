{-# OPTIONS --safe --without-K #-}

module Views.Structure where

open import Foundation
open import Evidence.Decision using (Choice; hit; miss; accepted)
open import Effects.Tree using (Signature; Arrow; Tree; _>>=_; done; _≈_; same; congruent)

private
  variable
    i j k ℓ : Level
    A : Set i
    B : Set j
    C : Set k

-- A legal observation is a function on the current view. Both the
-- decision and the dependent bindings are transported along equality.
module View {i j k} {X : Set i} {V : Set j} (forget : X → V) (Fields : V → Set k)
            (pattern-at : (v : V) → Choice (Fields v)) where
  Same : X → X → Set j
  Same x y = forget x ≡ forget y

  same-test : ∀ {x y} → Same x y →
              accepted (pattern-at (forget x)) ≡ accepted (pattern-at (forget y))
  same-test e = cong (λ v → accepted (pattern-at v)) e

  extracted : ∀ {x y} (p : x ≡ y) →
              subst (λ v → Choice (Fields v)) p (pattern-at x) ≡ pattern-at y
  extracted refl = refl

  same-bindings : ∀ {x y} (p : Same x y) →
                  subst (λ v → Choice (Fields v)) p (pattern-at (forget x)) ≡
                  pattern-at (forget y)
  same-bindings = extracted

  cannot-distinguish : (x y : X) → Same x y → accepted (pattern-at (forget x)) ≡ true →
                       accepted (pattern-at (forget y)) ≡ false → ⊥
  cannot-distinguish x y e yes-x no-y with trans (sym yes-x) (trans (same-test {x} {y} e) no-y)
  ... | ()

-- Public visibility does not affect equality. Both the private field
-- and the stored function have to be supplied to record reconstruction.
module Fields {i j k} (Index : Set i) (Secret : Index → Set j)
              (Read : (x : Index) → Secret x → Set k) where
  record Record : Set (i ⊔ j ⊔ k) where
    constructor pack
    field
      key : Index
      hidden : Secret key
      callback : ℕ → Read key hidden
  open Record public

  rebuild : Record → Record
  rebuild v = pack (key v) (hidden v) (callback v)

  eta : (v : Record) → rebuild v ≡ v
  eta v = refl

  -- A fixed implementation supplies an independent parent slot. It is
  -- computed from the complete source, never from the partially projected
  -- record or a default value of the parent.
  module Fixed {ℓ} (X : Set ℓ) (index : X → Index) (secret : (x : X) → Secret (index x))
               (method : (x : X) → ℕ → Read (index x) (secret x)) where
    coerce : X → Record
    coerce x = pack (index x) (secret x) (method x)

    bound : (x : X) (n : ℕ) → callback (coerce x) n ≡ method x n
    bound x n = refl

    project : (x : X) → key (coerce x) ≡ index x
    project x = refl

    congruent-at : ∀ {x y} → x ≡ y → coerce x ≡ coerce y
    congruent-at = cong coerce

-- A diamond commutes on every independent slot, including dependent
-- fields. The stronger definitional law is used for simple projections.
module Coherence (f g : A → B) (obs : B → C) where
  observe : ((x : A) → f x ≡ g x) → (x : A) → obs (f x) ≡ obs (g x)
  observe square x = cong obs (square x)

  impossible : (x : A) → ¬ (obs (f x) ≡ obs (g x)) → ¬ ((a : A) → f a ≡ g a)
  impossible x ne square = ne (observe square x)

diamond : (x : (A × B) × C) →
          fst (fst x) ≡ fst (fst (fst x) , snd x)
diamond x = refl

-- Inherited methods use only their defining view plus an abstract Self.
-- Calling a method yields a function value. The receiver input may have
-- effects and must be evaluated once, before either call.
module Receiver {i j k} {X : Set i} {Parent : Set j} (view : X → Parent)
                (R : X → Set k) (S : Signature) where
  Method : Set (i ⊔ k)
  Method = (self : X) → ℕ → Tree S (R self)

  property : Method → (x : X) → ℕ → Tree S (R x)
  property m x = m x

  static-call : Method → (x : X) → ℕ → Tree S (R x)
  static-call m x n = m x n

  method-law : (m : Method) (x : X) (n : ℕ) → property m x n ≡ static-call m x n
  method-law m x n = refl

  acquire : Method → Tree S X → Tree S (Σ X λ x → ℕ → Tree S (R x))
  acquire m receiver = receiver >>= λ x → done (x , m x)

  use-twice : Method → Tree S X → ℕ → ℕ → Tree S (Σ X λ x → R x × R x)
  use-twice m t a b = acquire m t >>= λ where
    (x , bound) → bound a >>= λ u → bound b >>= λ v → done (x , u , v)

  once : (m : Method) (t : Tree S X) (a b : ℕ) →
         use-twice m t a b ≈
         (t >>= λ x → m x a >>= λ u → m x b >>= λ v → done (x , u , v))
  once m (done x) a b = same (use-twice m (done x) a b)
  once m (Effects.Tree.ask c k) a b = Effects.Tree.step c λ r → once m (k r) a b

  open-self : (x : X) → Σ X λ y → view x ≡ view y
  open-self x = x , refl

  -- No polymorphic implementation can produce a fresh Self from the
  -- upper bound alone. A vacuous subtype is already a counterexample.
no-constructor : (P : Set i) → P → ¬ ((X : Set) → (X → P) → P → X)
no-constructor P p make = make ⊥ abort p
