{-# OPTIONS --safe --without-K #-}

module Evidence.Ordered where

open import Foundation
open import Evidence.Convoy
open import Evidence.Decision
open import Task.Tree using (Signature; Tree; _>>=_; done; ask; _≈_; same; step)

private
  variable
    i j k : Level
    S : Signature
    A : Set i

-- A derivation exposes exactly one success with all previous failures,
-- or a catch-all with all the failures. There is no out-of-order rule.
data First {i} : List (ProductMatch i) → Set (lsuc i) where
  otherwise : First []
  now : ∀ {p ps} → Proof p → First (p ∷ ps)
  later : ∀ {p ps} → (¬ Proof p) → First ps → First (p ∷ ps)

choose : (ps : List (ProductMatch i)) → First ps
choose [] = otherwise
choose (p ∷ ps) with establish p
... | yes w = now w
... | no ne = later ne (choose ps)

position : {ps : List (ProductMatch i)} → First ps → ℕ
position otherwise = 0
position (now _) = 0
position (later _ r) = suc (position r)

deterministic : {ps : List (ProductMatch i)} (a b : First ps) → position a ≡ position b
deterministic otherwise otherwise = refl
deterministic (now _) (now _) = refl
deterministic (now h) (later ne _) = abort (ne h)
deterministic (later ne _) (now h) = abort (ne h)
deterministic (later _ a) (later _ b) = cong suc (deterministic a b)

data Refuted {i} : List (ProductMatch i) → Set (lsuc i) where
  empty : Refuted []
  push : ∀ {p ps} → (¬ Proof p) → Refuted ps → Refuted (p ∷ ps)

catch-all : {ps : List (ProductMatch i)} (r : First ps) → position r ≡ length ps → Refuted ps
catch-all otherwise refl = empty
catch-all (now h) ()
catch-all (later ne r) eq = push ne (catch-all r (cancel eq))
  where
    cancel : ∀ {m n} → suc m ≡ suc n → m ≡ n
    cancel refl = refl

refutation : {ps : List (ProductMatch i)} {p : ProductMatch i} → At p ps → Refuted ps → ¬ Proof p
refutation here (push ne _) = ne
refutation (there a) (push _ r) = refutation a r

-- The result of a match is indexed by the original, saved subject.
module Cases {i j k} {X : Set i} (patterns : X → List (ProductMatch j))
             (R : X → Set k) where
  Branches : Set (i ⊔ lsuc j ⊔ k)
  Branches = (x : X) → First (patterns x) → R x

  eliminate : Branches → (x : X) → R x
  eliminate arms x = arms x (choose (patterns x))

  reindex : ∀ {ℓ} {Γ : Set ℓ} (σ : Γ → X) (arms : Branches) (γ : Γ) →
            eliminate arms (σ γ) ≡ arms (σ γ) (choose ((patterns ∘ σ) γ))
  reindex σ arms γ = refl

-- Constructor-local coverage. To fill an omitted branch, we require the
-- exposed field itself to have type Empty after specialization. An unknown
-- field and an arbitrary predicate are not constructors of Gap.
data Gap {i} : Set i → Set (lsuc i) where
  field-gap : {X : Set i} → Gap (X × ⊥)

fill : {X : Set i} {R : X → Set j} → Gap X → (x : X) → R x
fill field-gap (x , ())

no-gap : {X : Set i} → X → ¬ Gap X
no-gap (x , ()) field-gap

-- A fallback remains unreachable even when the original subject makes
-- requests. The request prefix is preserved for every answer, and the
-- supplied cases have priority. No runtime check is added.
module Coverage {i j k} {S : Signature} {X : Set i} {Y : Set j}
                (missing : Gap Y) (R : X ⊎ Y → Set k)
                (arm : (x : X) → Tree S (R (inl x))) where
  covered : (v : X ⊎ Y) → Tree S (R v)
  covered (inl x) = arm x
  covered (inr y) = fill {R = λ z → Tree S (R (inr z))} missing y

  schedule : ((v : X ⊎ Y) → Tree S (R v)) → Tree S (X ⊎ Y) → Tree S (Σ (X ⊎ Y) R)
  schedule f t = t >>= λ v → f v >>= λ b → done (v , b)

  priority : (f : (v : X ⊎ Y) → Tree S (R v)) → ((x : X) → f (inl x) ≡ arm x) →
             (t : Tree S (X ⊎ Y)) → schedule f t ≈ schedule covered t
  priority f h (done (inl x)) rewrite h x = same (schedule covered (done (inl x)))
  priority f h (done (inr y)) = fill
    {R = λ z → schedule f (done (inr z)) ≈ schedule covered (done (inr z))} missing y
  priority f h (ask c k) = step c λ r → priority f h (k r)


open import Arithmetic.Primitive using (When)

failed-bit : Gap (ℕ × When false)
failed-bit = field-gap

no-neutral : ¬ ((b : Bool) → Gap (ℕ × When b))
no-neutral all = no-gap (zero , tt) (all true)
