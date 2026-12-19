{-# OPTIONS --safe --without-K #-}

module Data.Matrix where

open import Foundation
open import Data.Dickson using (Fin; first; more; Vector)
open import Arithmetic.Natural

private
  variable
    m n k : ℕ
    A : Set

-- A row is data. Equality of rows is pointwise without an axiom
-- equating arbitrary functions.
data Row (A : Set) : ℕ → Set where
  nil : Row A 0
  cons : A → Row A n → Row A (suc n)

get : Row A n → Fin n → A
get (cons a xs) first = a
get (cons a xs) (more i) = get xs i

tabulate : (Fin n → A) → Row A n
tabulate {n = zero} f = nil
tabulate {n = suc n} f = cons (f first) (tabulate (λ i → f (more i)))

lookup : (f : Fin n → A) (i : Fin n) → get (tabulate f) i ≡ f i
lookup f first = refl
lookup f (more i) = lookup (λ j → f (more j)) i

pointwise : {a b : Row A n} → (∀ i → get a i ≡ get b i) → a ≡ b
pointwise {a = nil} {nil} e = refl
pointwise {a = cons x a} {cons y b} e =
  cong₂ cons (e first) (pointwise {a = a} {b} (λ i → e (more i)))

data Grade : Set where
  unknown weak strong : Grade

-- A strict edge entails the weak inequality as well.
data Fact : Grade → Bool → Set where
  known : Fact weak false
  forget : Fact strong false
  decrease : Fact strong true

private
  variable
    a b : Grade
    t u : Bool

includes : (a b : Grade) → Set
includes a b = ∀ {t} → Fact a t → Fact b t

equal : includes a b → includes b a → a ≡ b
equal {unknown} {unknown} f g = refl
equal {unknown} {weak} f g with g known
... | ()
equal {unknown} {strong} f g with g decrease
... | ()
equal {weak} {unknown} f g with f known
... | ()
equal {weak} {weak} f g = refl
equal {weak} {strong} f g with g decrease
... | ()
equal {strong} {unknown} f g with f decrease
... | ()
equal {strong} {weak} f g with f decrease
... | ()
equal {strong} {strong} f g = refl

infixr 5 _∨_
_∨_ : Bool → Bool → Bool
true ∨ b = true
false ∨ b = b

or-assoc : ∀ t u v → (t ∨ u) ∨ v ≡ t ∨ u ∨ v
or-assoc true u v = refl
or-assoc false u v = refl

-- Multiple paths choose the strongest fact. A sequential path requires
-- both links and is strict when either link is strict.
best : Grade → Grade → Grade
best unknown b = b
best strong b = strong
best weak unknown = weak
best weak weak = weak
best weak strong = strong

through : Grade → Grade → Grade
through unknown b = unknown
through weak b = b
through strong unknown = unknown
through strong weak = strong
through strong strong = strong

choose : (a b : Grade) → Fact (best a b) t → Fact a t ⊎ Fact b t
choose unknown b h = inr h
choose weak unknown h = inl h
choose weak weak h = inl h
choose weak strong h = inr h
choose strong b h = inl h

left : (b : Grade) → includes a (best a b)
left _ decrease = decrease
left _ forget = forget
left unknown known = known
left weak known = known
left strong known = forget

right : (a : Grade) → includes b (best a b)
right unknown h = h
right weak known = known
right weak forget = forget
right weak decrease = decrease
right strong known = forget
right strong forget = forget
right strong decrease = decrease

link : Fact a t → Fact b u → Fact (through a b) (t ∨ u)
link known h = h
link forget known = forget
link forget forget = forget
link forget decrease = decrease
link decrease known = decrease
link decrease forget = decrease
link decrease decrease = decrease

data Split (a b : Grade) : Bool → Set where
  via : ∀ {t u} → Fact a t → Fact b u → Split a b (t ∨ u)

unlink : (a b : Grade) → Fact (through a b) t → Split a b t
unlink unknown b ()
unlink weak b h = via known h
unlink strong unknown ()
unlink strong weak forget = via forget known
unlink strong weak decrease = via decrease known
unlink strong strong forget = via forget forget
unlink strong strong decrease = via decrease forget

maximum : (Fin n → Grade) → Grade
maximum {zero} f = unknown
maximum {suc n} f = best (f first) (maximum (λ i → f (more i)))

include : (f : Fin n → Grade) (i : Fin n) → includes (f i) (maximum f)
include f first h = left _ h
include f (more i) h = right _ (include (λ j → f (more j)) i h)

select : (f : Fin n → Grade) → Fact (maximum f) t → Σ (Fin n) (λ i → Fact (f i) t)
select {zero} f ()
select {suc n} f h with choose (f first) (maximum (λ j → f (more j))) h
... | inl p = first , p
... | inr p with select (λ j → f (more j)) p
...   | i , q = more i , q

-- Matrices are padded with unknown rows and columns for unused slots.
-- The same width therefore accommodates mutually recursive functions.
Matrix : ℕ → Set
Matrix n = Row (Row Grade n) n

entry : Matrix n → Fin n → Fin n → Grade
entry M i j = get (get M i) j

paths : Matrix n → Matrix n → Fin n → Fin n → Fin n → Grade
paths M N i k j = through (entry M i j) (entry N j k)

infixl 7 _∙_
_∙_ : Matrix n → Matrix n → Matrix n
M ∙ N = tabulate λ i → tabulate λ k → maximum (paths M N i k)

compute : (M N : Matrix n) (i k : Fin n) → entry (M ∙ N) i k ≡ maximum (paths M N i k)
compute M N i k =
  trans (cong (λ row → get row k) (lookup (λ i → tabulate λ k → maximum (paths M N i k)) i))
        (lookup (λ k → maximum (paths M N i k)) k)

compose : (M N : Matrix n) {i j k : Fin n} → Fact (entry M i j) t → Fact (entry N j k) u →
          Fact (entry (M ∙ N) i k) (t ∨ u)
compose M N {i} {j} {k} p q = subst (λ g → Fact g _) (sym (compute M N i k))
  (include (paths M N i k) j (link p q))

decompose : (M N : Matrix n) {i k : Fin n} → Fact (entry (M ∙ N) i k) t →
            Σ (Fin n) λ j → Split (entry M i j) (entry N j k) t
decompose M N {i} {k} p with select (paths M N i k) (subst (λ g → Fact g _) (compute M N i k) p)
... | j , q = j , unlink (entry M i j) (entry N j k) q


forward : (M N P : Matrix n) (i l : Fin n) →
          includes (entry ((M ∙ N) ∙ P) i l) (entry (M ∙ (N ∙ P)) i l)
forward M N P i l h with decompose (M ∙ N) P {i} {l} h
... | k , via {u = v} mn p with decompose M N {i} {k} mn
...   | j , via {t} {u} m n = subst (Fact _) (sym (or-assoc t u v))
  (compose M (N ∙ P) {i} {j} {l} m (compose N P {j} {k} {l} n p))

backward : (M N P : Matrix n) (i l : Fin n) →
           includes (entry (M ∙ (N ∙ P)) i l) (entry ((M ∙ N) ∙ P) i l)
backward M N P i l h with decompose M (N ∙ P) {i} {l} h
... | j , via {t} m np with decompose N P {j} {l} np
...   | k , via {u} {v} n p = subst (Fact _) (or-assoc t u v)
  (compose (M ∙ N) P {i} {k} {l} (compose M N {i} {j} {k} m n) p)

associative : (M N P : Matrix n) → (M ∙ N) ∙ P ≡ M ∙ (N ∙ P)
associative M N P = pointwise {a = (M ∙ N) ∙ P} {b = M ∙ (N ∙ P)} λ i →
  pointwise {a = get ((M ∙ N) ∙ P) i} {b = get (M ∙ (N ∙ P)) i} λ l →
    equal (forward M N P i l) (backward M N P i l)

Inequality : Bool → ℕ → ℕ → Set
Inequality false = _≤_
Inequality true = _<_

chain : (t u : Bool) → Inequality t k m → Inequality u n k → Inequality (t ∨ u) n m
chain false false p q = ≤-trans q p
chain false true p q = ≤-trans q p
chain true false p q = ≤-trans (rise q) p
chain true true p q = ≤-trans (≤-step q) p

Obeys : Matrix n → Vector n → Vector n → Set
Obeys M x y = ∀ i j {t} → Fact (entry M i j) t → Inequality t (y j) (x i)

-- The middle argument is existential. A descent on one parameter of
-- the first call cannot be combined with an unrelated second parameter.
combine : (M N : Matrix n) {x y z : Vector n} → Obeys M x y → Obeys N y z → Obeys (M ∙ N) x z
combine M N p q i k h with decompose M N {i} {k} h
... | j , via {t} {u} first-step second-step = chain t u (p i j first-step) (q j k second-step)
