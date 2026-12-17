{-# OPTIONS --safe --without-K #-}

module Evidence.Tuple where

open import Foundation
open import Evidence.Decision using (Choice; hit; miss)
open import Task.Tree using (Signature; Host)
open import Task.Structured using (Task; done; _>>=ᵗ_; sequential; sequential-bind)

-- The leaves of a direct tuple in depth-first source order. Later types
-- can depend on earlier values. An already built pair is one leaf.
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

-- A row may reject, accept without demanding the rest (a wildcard),
-- or inspect the next slot. Bindings are local to the continuation.
data Row (R : Set) : Shape → Set₁ where
  reject : Row R s
  accept : R → Row R s
  inspect : ((x : A) → Row R (B x)) → Row R (slot A B)

decide : Row R s → Values s → Choice R
decide reject _ = miss
decide (accept r) _ = hit r
decide (inspect f) (x , xs) = decide (f x) xs

-- The saved prefix specializes every remaining row. A rejected arm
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

-- A whole-value binding forces every remaining component, including
-- ignored ones. It can supply the dependent tuple to the result.
capture : (s : Shape) → (Values s → R) → Row R s
capture unit k = accept (k tt)
capture (slot A B) k = inspect λ x → capture (B x) (λ xs → k (x , xs))

capture-value : (s : Shape) (k : Values s → R) (v : Values s) →
                decide (capture s k) v ≡ hit (k v)
capture-value unit k tt = refl
capture-value (slot A B) k (x , xs) = capture-value (B x) (λ ys → k (x , ys)) xs

-- Number slots, not their results. Equal component values still occupy
-- distinct positions. No constructor can express a skipped or repeated read.
data Prefix : ℕ → List ℕ → Set where
  stop : ∀ {i} → Prefix i []
  take : ∀ {i xs} → Prefix (suc i) xs → Prefix i (i ∷ xs)

reads : ℕ → Row R s → Values s → List ℕ
reads i reject _ = []
reads i (accept _) _ = []
reads i (inspect f) (x , xs) = i ∷ reads (suc i) (f x) xs

prefix : (i : ℕ) (p : Row R s) (v : Values s) → Prefix i (reads i p v)
prefix i reject v = stop
prefix i (accept r) v = stop
prefix i (inspect f) (x , xs) = take (prefix (suc i) (f x) xs)

all : ℕ → (s : Shape) → Values s → List ℕ
all i unit tt = []
all i (slot A B) (x , xs) = i ∷ all (suc i) (B x) xs

strict : (i : ℕ) (s : Shape) (k : Values s → R) (v : Values s) →
         reads i (capture s k) v ≡ all i s v
strict i unit k tt = refl
strict i (slot A B) k (x , xs) = cong (i ∷_) (strict (suc i) (B x) (λ ys → k (x , ys)) xs)

-- Each slot can suspend. Bind is introduced once at the inspection site,
-- outside the choice of rows. No bind is generated for a skipped suffix.
data Inputs (S : Signature) : Shape → Set₁ where
  empty : Inputs S unit
  cell : Task S A → ((x : A) → Inputs S (B x)) → Inputs S (slot A B)

values : Host S → Inputs S s → Values s
values h empty = tt
values h (cell t rest) = sequential h t , values h (rest (sequential h t))

mark : ℕ → List ℕ × Choice R → List ℕ × Choice R
mark i (xs , result) = (i ∷ xs) , result

run : ℕ → Row R s → Inputs S s → Task S (List ℕ × Choice R)
run i reject input = done ([] , miss)
run i (accept r) input = done ([] , hit r)
run i (inspect f) (cell t rest) =
  t >>=ᵗ λ x → run (suc i) (f x) (rest x) >>=ᵗ λ r → done (mark i r)

-- This model uses the deterministic, total sequential interpreter only.
-- In particular it makes no assumption that two concurrent races agree.
simulation : (h : Host S) (i : ℕ) (p : Row R s) (u : Inputs S s) →
             sequential h (run i p u) ≡ (reads i p (values h u) , decide p (values h u))
simulation h i reject u = refl
simulation h i (accept r) u = refl
simulation h i (inspect f) (cell t rest) =
  trans (sequential-bind h t
           (λ y → run (suc i) (f y) (rest y) >>=ᵗ λ r → done (mark i r)))
        (trans (sequential-bind h (run (suc i) (f x) (rest x)) (λ r → done (mark i r)))
               (cong (mark i) (simulation h (suc i) (f x) (rest x))))
  where
  x = sequential h t

shared : (h : Host S) (i : ℕ) (ps : List (Row R s)) (u : Inputs S s) →
         let r = sequential h (run i (merge ps) u)
         in Prefix i (fst r) × (snd r ≡ ordered ps (values h u))
shared h i ps u rewrite simulation h i (merge ps) u =
  prefix i (merge ps) (values h u) , ordered-merge ps (values h u)
