{-# OPTIONS --safe --without-K #-}

module Evidence.Coverage where

open import Foundation
open import Arithmetic.Primitive using (When)
open import Arithmetic.Integer using (pos; neg)
open import Evidence.Matrix hiding (present)
open import Effects.Tree using (Signature; Tree; save; _≈_; ask; done; step; same)

private
  variable
    s : Shape
    A : Set
    ps : List (Pattern s)
    x : El s

-- Keep negative evidence for every preceding row. The union decides
-- coverage, never the order of execution or which payload is returned.
data Selected {s} (x : El s) : List (Pattern s) → Set where
  first : ∀ {p ps} → When (matches p x) → Selected x (p ∷ ps)
  skip : ∀ {p ps} → (¬ When (matches p x)) → Selected x ps → Selected x (p ∷ ps)

index : ∀ {s} {x : El s} {ps : List (Pattern s)} → Selected x ps → ℕ
index (first h) = 0
index (skip _ r) = suc (index r)

unique : ∀ {s} {x : El s} {ps : List (Pattern s)} (a b : Selected x ps) → index a ≡ index b
unique (first h) (first h′) = refl
unique (first h) (skip n b) = abort (n h)
unique (skip n a) (first h) = abort (n h)
unique (skip _ a) (skip _ b) = cong suc (unique a b)

select : (ps : List (Pattern s)) (x : El s) → When (union ps x) → Selected x ps
select [] x ()
select (p ∷ ps) x h with matches p x in eq
... | true = first (subst When (sym eq) tt)
... | false = skip (subst When eq) (select ps x h)

present : ∀ {s} {x : El s} {ps : List (Pattern s)} → Selected x ps → When (union ps x)
present {x = x} {ps = p ∷ ps} (first h) with matches p x
... | true = tt
... | false = abort h
present {x = x} {ps = p ∷ ps} (skip n r) with matches p x
... | true = tt
... | false = present r

-- A record may expose a direct, independently checked decision field.
-- Without one, choose the trivial guard. A private field, an unrelated
-- assumption or a merely neutral type gives no extra restriction here.
Input : Pattern s → Set
Input {s} g = Σ (El s) (λ x → When (matches g x))

record Gap {s} (g : Pattern s) (ps : List (Pattern s)) : Set where
  constructor gap
  field
    sample : Input g
    missing : ¬ When (union ps (fst sample))

Covers : Pattern s → List (Pattern s) → Set
Covers g ps = (v : Input g) → When (union ps (fst v))

incompatible : {g : Pattern s} {ps : List (Pattern s)} → Gap g ps → ¬ Covers g ps
incompatible (gap v n) all = n (all v)

-- This finite decision procedure returns either a proof for *every*
-- value or a concrete well-formed value not covered by any row.
module Check {s} (g : Pattern s) (rows : List (Pattern s)) where
  valid : El s → Set
  valid x = When (matches g x) → When (union rows x)

  scan : (xs : List (El s)) →
         ((x : El s) → At x xs → valid x) ⊎ Gap g rows
  scan [] = inl (λ _ ())
  scan (x ∷ xs) with scan xs
  ... | inr w = inr w
  ... | inl ih with matches g x in eg | union rows x in er
  ...   | true | false = inr (gap (x , subst When (sym eg) tt) (subst When er))
  ...   | false | _ = inl λ where
      .x here h → abort (subst When eg h)
      y (there i) → ih y i
  ...   | true | true = inl λ where
      .x here _ → subst When (sym er) tt
      y (there i) → ih y i

  literals = keys g ++ support rows

  lift : ((y : El s) → At y (samples s literals) → valid y) → Covers g rows
  lift checked (x , ok) with represent s literals x
  ... | y , i , h =
    subst When (sym (stable-rows rows (suffix (keys g)) h))
      (checked y i (subst When (stable g prefix h) ok))

  decide : Covers g rows ⊎ Gap g rows
  decide with scan (samples s literals)
  ... | inl all = inl (lift all)
  ... | inr w = inr w

  -- The elaborator may insert an impossible residual arm only after
  -- the check succeeds. The effect trace of the original subject is
  -- unchanged, and no eliminator examines the erased guard at runtime.
  module Execute {i} {S : Signature} (R : Input g → Set i)
                 (arms : (v : Input g) → ℕ → Tree S (R v))
                 (proof : Covers g rows) where
    actual : (v : Input g) → Selected (fst v) rows
    actual v = select rows (fst v) (proof v)

    run : ((v : Input g) → Selected (fst v) rows) →
          Tree S (Input g) → Tree S (Σ (Input g) R)
    run choose t = save {P = R} t (λ v → arms v (index (choose v)))

    preserves : (f : (v : Input g) → Selected (fst v) rows) →
                (t : Tree S (Input g)) → run f t ≈ run actual t
    preserves f (done v) rewrite unique (f v) (actual v) = same _
    preserves f (ask c k) = step c λ r → preserves f (k r)

-- Closed examples reduce through the checker, not a supplied witness.
complete? : {g : Pattern s} {ps : List (Pattern s)} → Covers g ps ⊎ Gap g ps → Bool
complete? (inl _) = true
complete? (inr _) = false

p q r : Pattern (pair bit bit)
p = both (bool true) any
q = both any (bool true)
r = both (bool false) (bool false)

matrix : complete? (Check.decide any (p ∷ q ∷ r ∷ [])) ≡ true
matrix = refl

misses-both-false : complete? (Check.decide any (p ∷ q ∷ [])) ≡ false
misses-both-false = refl

first-overlap : index (select (p ∷ q ∷ r ∷ []) (true , true) tt) ≡ 0
first-overlap = refl

small : Pattern (either number bit)
small = left (int (neg 19))

guarded : complete? (Check.decide small (small ∷ [])) ≡ true
guarded = refl

open-domain : complete? (Check.decide any (small ∷ left (int (pos 0)) ∷ right any ∷ [])) ≡ false
open-domain = refl
