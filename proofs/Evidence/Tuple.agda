{-# OPTIONS --safe --without-K #-}

module Evidence.Tuple where

open import Foundation
open import Evidence.Decision using (Choice; hit; miss)
open import Task.Tree using (Signature; Host)
open import Task.Structured using (Task; done; _>>=ᵗ_; sequential; sequential-bind)

-- A telescope of data, not a sequence of pattern environments. The type
-- of a later slot may depend on an earlier value, never on an arm.
data Shape : Set₁ where
  unit : Shape
  slot : (A : Set) → (A → Shape) → Shape

Values : Shape → Set
Values unit = ⊤
Values (slot A B) = Σ A λ x → Values (B x)

private
  variable
    A R : Set
    B : A → Shape
    s : Shape
    S : Signature

-- A wildcard need not inspect a value. All slots have already been built.
data Row (R : Set) : Shape → Set₁ where
  reject : Row R s
  accept : R → Row R s
  inspect : ((x : A) → Row R (B x)) → Row R (slot A B)

decide : Row R s → Values s → Choice R
decide reject _ = miss
decide (accept r) _ = hit r
decide (inspect f) (x , xs) = decide (f x) xs

-- A projection specializes every remaining row. A rejected arm
-- passes only the original values to its successor, never its bindings.
advance : Row R (slot A B) → (x : A) → Row R (B x)
advance reject x = reject
advance (accept r) x = accept r
advance (inspect f) x = f x

reuse : (q : Row R (slot A B)) (x : A) (xs : Values (B x)) →
        decide (advance q x) xs ≡ decide q (x , xs)
reuse reject x xs = refl
reuse (accept r) x xs = refl
reuse (inspect f) x xs = refl

infixr 4 _orElse_
_orElse_ : Row R s → Row R s → Row R s
reject orElse q = q
accept r orElse q = accept r
inspect f orElse q = inspect λ x → f x orElse advance q x

first : Choice R → Choice R → Choice R
first miss later = later
first (hit x) later = hit x

-- Fusion is valid for dependent products and arbitrary overlapping rows.
priority : (p q : Row R s) (v : Values s) →
           decide (p orElse q) v ≡ first (decide p v) (decide q v)
priority reject q v = refl
priority (accept r) q v = refl
priority (inspect f) q (x , xs) =
  trans (priority (f x) (advance q x) xs)
        (cong (first (decide (f x) xs)) (reuse q x xs))

merge : List (Row R s) → Row R s
merge [] = reject
merge (p ∷ ps) = p orElse merge ps

ordered : List (Row R s) → Values s → Choice R
ordered [] v = miss
ordered (p ∷ ps) v = first (decide p v) (ordered ps v)

ordered-merge : (ps : List (Row R s)) (v : Values s) →
                decide (merge ps) v ≡ ordered ps v
ordered-merge [] v = refl
ordered-merge (p ∷ ps) v =
  trans (priority p (merge ps) v) (cong (first (decide p v)) (ordered-merge ps v))

-- A whole-value binding reconstructs the same dependent tuple.
capture : (s : Shape) → (Values s → R) → Row R s
capture unit k = accept (k tt)
capture (slot A B) k = inspect λ x → capture (B x) (λ xs → k (x , xs))

capture-value : (s : Shape) (k : Values s → R) (v : Values s) →
                decide (capture s k) v ≡ hit (k v)
capture-value unit k tt = refl
capture-value (slot A B) k (x , xs) = capture-value (B x) (λ ys → k (x , ys)) xs

-- Equal component values still occupy distinct source positions.
all : ℕ → (s : Shape) → Values s → List ℕ
all i unit tt = []
all i (slot A B) (x , xs) = i ∷ all (suc i) (B x) xs

-- There is no row argument to construction, even if the first arm is `_`.
data Inputs (S : Signature) : Shape → Set₁ where
  empty : Inputs S unit
  cell : Task S A → ((x : A) → Inputs S (B x)) → Inputs S (slot A B)

values : Host S → Inputs S s → Values s
values h empty = tt
values h (cell t rest) = sequential h t , values h (rest (sequential h t))

build : ℕ → Inputs S s → (List ℕ → Values s → Task S R) → Task S R
build i empty k = k [] tt
build i (cell t rest) k =
  t >>=ᵗ λ x → build (suc i) (rest x) (λ log xs → k (i ∷ log) (x , xs))

-- The sequential observer sees every slot once, before any continuation.
strict : (h : Host S) (i : ℕ) (u : Inputs S s) (k : List ℕ → Values s → Task S R) →
         sequential h (build i u k) ≡ sequential h (k (all i s (values h u)) (values h u))
strict h i empty k = refl
strict h i (cell t rest) k =
  trans (sequential-bind h t
           (λ x → build (suc i) (rest x) (λ log xs → k (i ∷ log) (x , xs))))
        (strict h (suc i) (rest v) (λ log xs → k (i ∷ log) (v , xs)))
  where
  v = sequential h t

run : ℕ → Row R s → Inputs S s → Task S (List ℕ × Choice R)
run i p u = build i u (λ log v → done (log , decide p v))

shared : (h : Host S) (i : ℕ) (ps : List (Row R s)) (u : Inputs S s) →
         let r = sequential h (run i (merge ps) u)
         in (fst r ≡ all i s (values h u)) × (snd r ≡ ordered ps (values h u))
shared h i ps u rewrite strict h i u (λ log v → done (log , decide (merge ps) v)) =
  refl , ordered-merge ps (values h u)
