{-# OPTIONS --safe --without-K #-}

module Task.Tree where

open import Foundation

-- Request signatures pair a request type with a dependent reply family.
-- Only the request and its reply fibre occur in the strictly positive tree.
record Protocol (u v : Level) : Set (lsuc (u ⊔ v)) where
  constructor signature
  field
    Command : Set u
    Reply   : Command → Set v

open Protocol public

-- The small instance is used by the pure kernel and the trace examples.
Signature : Set₁
Signature = Protocol lzero lzero

∅ : Signature
∅ = signature ⊥ (λ ())

infixr 5 _⊕_
_⊕_ : Signature → Signature → Signature
S ⊕ T = signature (Command S ⊎ Command T) λ where
  (inl c) → Reply S c
  (inr c) → Reply T c

private
  variable
    i j k ℓ : Level
    A : Set i
    B : Set j
    C : Set k
    S T U : Signature

data Tree (S : Signature) (A : Set i) : Set i where
  done : A → Tree S A
  ask  : (c : Command S) → (Reply S c → Tree S A) → Tree S A

Arrow : (S : Signature) → (A : Set i) → (A → Set j) → Set (i ⊔ j)
Arrow S A B = (a : A) → Tree S (B a)

request : (S : Signature) (c : Command S) → Tree S (Reply S c)
request S c = ask c done

infixl 1 _>>=_
_>>=_ : Tree S A → (A → Tree S B) → Tree S B
done a >>= f = f a
ask c k >>= f = ask c λ r → k r >>= f

-- A value obtained from a request tree can index the rest of the computation.
-- Re-exporting the index packages it with the dependent result.
save : {P : A → Set j} → Tree S A → Arrow S A P → Tree S (Σ A P)
save input f = input >>= λ a → f a >>= λ b → done (a , b)

run : Tree ∅ A → A
run (done a) = a
run (ask () _)

run-pure : (x : Tree ∅ A) → done (run x) ≡ x
run-pure (done a) = refl
run-pure (ask () _)

Host : ∀ {u v} → Protocol u v → Set (u ⊔ v)
Host S = (c : Command S) → Reply S c

answer : Host S → Tree S A → A
answer h (done a) = a
answer h (ask c k) = answer h (k (h c))

answer-bind : (h : Host S) (x : Tree S A) (f : A → Tree S B) →
              answer h (x >>= f) ≡ answer h (f (answer h x))
answer-bind h (done a) f = refl
answer-bind h (ask c k) f = answer-bind h (k (h c)) f

-- Pointwise agreement at all responses, including an empty response.
-- Relating trees this way never requires equality of functions.
data Rel {i j ℓ} {S : Signature} {A : Set i} {B : Set j}
         (R : A → B → Set ℓ) : Tree S A → Tree S B → Set (i ⊔ j ⊔ ℓ) where
  result : ∀ {a b} → R a b → Rel R (done a) (done b)
  step : (c : Command S) {f : Reply S c → Tree S A} {g : Reply S c → Tree S B} →
         ((r : Reply S c) → Rel R (f r) (g r)) → Rel R (ask c f) (ask c g)

infix 3 _≈_
_≈_ : Tree S A → Tree S A → Set _
_≈_ = Rel _≡_

same : (t : Tree S A) → t ≈ t
same (done x) = result refl
same (ask c k) = step c λ r → same (k r)

flip : {x y : Tree S A} → x ≈ y → y ≈ x
flip (result refl) = result refl
flip (step c k) = step c λ r → flip (k r)

-- Eliminate the second relation at arbitrary endpoints. Its answer
-- family can then be used without assuming injectivity of a transported
-- request, or equality of its continuation functions.
private
  Extend : Tree S A → Tree S A → Set _
  Extend (done a) y = done a ≈ y
  Extend {S = S} {A = A} (ask c f) y =
    ∀ {g : Reply S c → Tree S A} →
    ((r : Reply S c) → ∀ {w} → f r ≈ w → g r ≈ w) → ask c g ≈ y

  extend : {x y : Tree S A} → x ≈ y → Extend x y
  extend (result p) = result p
  extend (step c q) = λ k → step c λ r → k r (q r)

chain : {x y z : Tree S A} → x ≈ y → y ≈ z → x ≈ z
chain (result refl) q = q
chain (step c p) q = extend q λ r s → chain (p r) s

bind-rel : ∀ {u v} {D : Set u} {R : A → B → Set ℓ} {Q : C → D → Set v}
           {x : Tree S A} {y : Tree S B} {f : A → Tree S C} {g : B → Tree S D} →
           Rel R x y → (∀ {a b} → R a b → Rel Q (f a) (g b)) →
           Rel Q (x >>= f) (y >>= g)
bind-rel (result p) k = k p
bind-rel (step c p) k = step c λ r → bind-rel (p r) k

congruent : {x y : Tree S A} (f g : A → Tree S B) → x ≈ y →
            ((a : A) → f a ≈ g a) → (x >>= f) ≈ (y >>= g)
congruent f g e p = bind-rel {f = f} {g = g} e λ { {a} refl → p a }

right-id : (x : Tree S A) → (x >>= done) ≈ x
right-id (done a) = result refl
right-id (ask c k) = step c λ r → right-id (k r)

associate : (x : Tree S A) (f : A → Tree S B) (g : B → Tree S C) →
            ((x >>= f) >>= g) ≈ (x >>= λ a → f a >>= g)
associate (done a) f g = same (f a >>= g)
associate (ask c k) f g = step c λ r → associate (k r) f g

-- A proof of well-foundedness permits any reply at a node, with no
-- requirement that the reply type be inhabited or finitely enumerable.
data Finite {i} {S : Signature} {A : Set i} : Tree S A → Set i where
  leaf : (a : A) → Finite (done a)
  node : (c : Command S) {k : Reply S c → Tree S A} →
         ((r : Reply S c) → Finite (k r)) → Finite (ask c k)

finite : (t : Tree S A) → Finite t
finite (done a) = leaf a
finite (ask c k) = node c λ r → finite (k r)

-- A reducing computation has an actual child at every step. No such
-- infinite chain can start at a well-founded request tree.
data Child {i} {S : Signature} {A : Set i} : Tree S A → Tree S A → Set i where
  reply : (c : Command S) (k : Reply S c → Tree S A) (r : Reply S c) →
          Child (k r) (ask c k)

Replies : Tree S A → Tree S A → Set _
Replies t (done a) = Σ (t ≡ done a) (λ _ → ⊥)
Replies {S = S} t (ask c k) = Σ (Reply S c) (λ r → t ≡ k r)

child-of : {t u : Tree S A} → Child t u → Replies t u
child-of (reply c k r) = r , refl

no-loop : {t : Tree S A} → Finite t → (xs : ℕ → Tree S A) →
          xs zero ≡ t → ((n : ℕ) → Child (xs (suc n)) (xs n)) → ⊥
no-loop (leaf a) xs eq edges with subst (Child (xs 1)) eq (edges zero)
... | ()
no-loop (node c ih) xs eq edges with child-of (subst (Child (xs 1)) eq (edges zero))
... | r , sub = no-loop (ih r) (λ n → xs (suc n)) sub (λ n → edges (suc n))
