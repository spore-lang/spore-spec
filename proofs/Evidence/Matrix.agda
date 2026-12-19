{-# OPTIONS --safe --without-K #-}

module Evidence.Matrix where

open import Foundation
open import Arithmetic.Integer using (ℤ; pos; neg)
open import Arithmetic.Natural using (_<_; _≤_; rise; ≤-step; ≤-trans; ≤-refl; strict; below-sum)
open import Evidence.Decision using (accepted; literal; integer?)

-- Each record/tuple is a product of its independent visible fields.
-- A variant is a sum. A column with no test is opaque even if its
-- implementation has more data. These shapes describe a finite split
-- of a view, not a bound on the values of its integer columns.
data Shape : Set where
  leaf bit number : Shape
  pair either : Shape → Shape → Shape

El : Shape → Set
El leaf = ⊤
El bit = Bool
El number = ℤ
El (pair s t) = El s × El t
El (either s t) = El s ⊎ El t

private
  variable
    s t : Shape
    A B : Set
    k x : ℤ
    xs ys : List ℤ

data Pattern : Shape → Set where
  any : Pattern s
  bool : Bool → Pattern bit
  int : ℤ → Pattern number
  both : Pattern s → Pattern t → Pattern (pair s t)
  left : Pattern s → Pattern (either s t)
  right : Pattern t → Pattern (either s t)

infixr 5 _and_
infixr 4 _or_
_and_ _or_ : Bool → Bool → Bool
true and b = b
false and _ = false
true or _ = true
false or b = b

matches : Pattern s → El s → Bool
matches any _ = true
matches (bool true) b = b
matches (bool false) true = false
matches (bool false) false = true
matches (int k) x = accepted (literal k x)
matches (both p q) (x , y) = matches p x and matches q y
matches (left p) (inl x) = matches p x
matches (left p) (inr _) = false
matches (right p) (inl _) = false
matches (right p) (inr x) = matches p x

union : List (Pattern s) → El s → Bool
union [] _ = false
union (p ∷ ps) x = matches p x or union ps x

keys : Pattern s → List ℤ
keys any = []
keys (bool _) = []
keys (int k) = k ∷ []
keys (both p q) = keys p ++ keys q
keys (left p) = keys p
keys (right p) = keys p

support : List (Pattern s) → List ℤ
support [] = []
support (p ∷ ps) = keys p ++ support ps

-- One additional, provably fresh integer represents the entire residual
-- class. No density, cutoff or overflow assumption is made.
bound : List ℤ → ℕ
bound [] = 0
bound (pos n ∷ ns) = suc n + bound ns
bound (neg _ ∷ ns) = bound ns

below-right : (m n : ℕ) → n ≤ m + n
below-right 0 n = ≤-refl n
below-right (suc m) n = ≤-step (below-right m n)

below : ∀ {n} → At (pos n) xs → n < bound xs
below {xs = pos n ∷ ns} here = below-sum (suc n) (bound ns)
below {xs = pos m ∷ ns} (there p) = ≤-trans (below p) (below-right (suc m) (bound ns))
below {xs = neg _ ∷ _} (there p) = below p

fresh : (ks : List ℤ) → ¬ At (pos (bound ks)) ks
fresh ks p = strict (below p)

present : (x : ℤ) (ks : List ℤ) → Dec (At x ks)
present x [] = no λ ()
present x (y ∷ ys) with integer? x y
... | yes refl = yes here
... | no neq with present x ys
...   | yes p = yes (there p)
...   | no not-there = no λ where
    here → neq refl
    (there p) → not-there p

outside : ¬ At x xs → At k xs → accepted (literal k x) ≡ false
outside {x} {xs} {k} absent p with integer? x k
... | yes refl = abort (absent p)
... | no _ = refl

-- Agreement is weaker than value equality in every numerical position.
-- It is strong enough to preserve all tests, including nested tests.
Agree : (s : Shape) → List ℤ → El s → El s → Set
Agree leaf ks x y = x ≡ y
Agree bit ks x y = x ≡ y
Agree number ks x y = ∀ k → At k ks → accepted (literal k x) ≡ accepted (literal k y)
Agree (pair s t) ks (a , b) (c , d) = Agree s ks a c × Agree t ks b d
Agree (either s t) ks (inl a) (inl b) = Agree s ks a b
Agree (either s t) ks (inr a) (inr b) = Agree t ks a b
Agree (either s t) ks _ _ = ⊥

prefix : ∀ {a : A} {us vs} → At a us → At a (us ++ vs)
prefix here = here
prefix (there p) = there (prefix p)

suffix : ∀ {a : A} {vs} → (us : List A) → At a vs → At a (us ++ vs)
suffix [] p = p
suffix (u ∷ us) p = there (suffix us p)

mapped : ∀ {a : A} {us} (f : A → B) → At a us → At (f a) (map f us)
mapped f here = here
mapped f (there p) = there (mapped f p)

cross : List A → List B → List (A × B)
cross [] ys = []
cross (x ∷ xs) ys = map (x ,_) ys ++ cross xs ys

paired : ∀ {a : A} {b : B} {us vs} → At a us → At b vs → At (a , b) (cross us vs)
paired here p = prefix (mapped (_ ,_) p)
paired {vs = vs} (there {y = x} q) p = suffix (map (x ,_) vs) (paired q p)

samples : (s : Shape) → List ℤ → List (El s)
samples leaf ks = tt ∷ []
samples bit ks = false ∷ true ∷ []
samples number ks = pos (bound ks) ∷ ks
samples (pair s t) ks = cross (samples s ks) (samples t ks)
samples (either s t) ks = map inl (samples s ks) ++ map inr (samples t ks)

represent : (s : Shape) (ks : List ℤ) (x : El s) →
            Σ (El s) λ y → At y (samples s ks) × Agree s ks x y
represent leaf ks tt = tt , here , refl
represent bit ks false = false , here , refl
represent bit ks true = true , there here , refl
represent number ks x with present x ks
... | yes p = x , there p , λ k _ → refl
... | no absent = pos (bound ks) , here ,
  λ k h → trans (outside absent h) (sym (outside (fresh ks) h))
represent (pair s t) ks (x , y) with represent s ks x | represent t ks y
... | a , i , p | b , j , q = (a , b) , paired i j , p , q
represent (either s t) ks (inl x) with represent s ks x
... | a , i , p = inl a , prefix (mapped inl i) , p
represent (either s t) ks (inr x) with represent t ks x
... | a , i , p = inr a , suffix (map inl (samples s ks)) (mapped inr i) , p

infix 4 _⊆_
_⊆_ : List ℤ → List ℤ → Set
xs ⊆ ys = ∀ {k} → At k xs → At k ys

stable : ∀ {ks x y} → (p : Pattern s) → keys p ⊆ ks → Agree s ks x y → matches p x ≡ matches p y
stable any inc h = refl
stable (bool b) inc refl = refl
stable (int k) inc h = h k (inc here)
stable {x = x , y} {u , v} (both p q) inc (a , b) =
  cong₂ _and_ (stable p (λ h → inc (prefix h)) a)
              (stable q (λ h → inc (suffix (keys p) h)) b)
stable {x = inl x} {inl y} (left p) inc h = stable p inc h
stable {x = inr x} {inr y} (left p) inc h = refl
stable {x = inl x} {inl y} (right p) inc h = refl
stable {x = inr x} {inr y} (right p) inc h = stable p inc h

stable-rows : ∀ {ks x y} → (ps : List (Pattern s)) → support ps ⊆ ks → Agree s ks x y →
              union ps x ≡ union ps y
stable-rows [] inc h = refl
stable-rows (p ∷ ps) inc h =
  cong₂ _or_ (stable p (λ a → inc (prefix a)) h)
             (stable-rows ps (λ a → inc (suffix (keys p) a)) h)
