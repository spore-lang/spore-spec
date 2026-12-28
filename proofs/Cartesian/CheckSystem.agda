{-# OPTIONS --safe --without-K #-}

-- Compare all active pairs. The test on the leaves is a parameter.
-- A conflict can always be specialized to endpoints. The
-- endpoint test here applies only to existence of overlaps.
module Cartesian.CheckSystem where

open import Foundation
open import Cartesian.Faces using
  (Dim; end; var; Face; const; meet; join; test; test-in; test-out; Holds; act-dim; _·_;
   Cof; surface; diagonal; both; either; Active) renaming (restrict to pull-face)
open import Cartesian.Decision using (Decide)
open import Cartesian.Uniform using (World; world; to; restrict-side; module FacesOf)
open import Cartesian.Kripke using (carry)
import Cartesian.Cover as Original
import Cartesian.FaceCases as Cases

private
  variable
    X V L : Set
    φ ψ : Cof X

-- A leaf can hold a path label or an entire side expression.
data Cover (X L : Set) : Cof X → Set where
  vacant : Cover X L (surface (const false))
  one : ∀ {φ} → L → Cover X L φ
  union : ∀ {φ ψ} → Cover X L φ → Cover X L ψ → Cover X L (either φ ψ)

pick : Cover X L φ → (α : X → Dim V) → Active φ α → L
pick vacant _ ()
pick (one l) _ _ = l
pick (union c d) α (inl p) = pick c α p
pick (union c d) α (inr q) = pick d α q

-- Carrying an already true guard preserves the selected clause.
-- Another clause may become active, but coherence covers that case.
fixed : (c : Cover X L φ) (α : X → Dim V) (p : Active φ var) →
  pick c α (carry (to (world V α)) φ p) ≡ pick c var p
fixed vacant α ()
fixed (one _) α _ = refl
fixed (union b c) α (inl p) = fixed b α p
fixed (union b c) α (inr q) = fixed c α q

-- A change of names acts on the shape and on each clause. The
-- two maps on face witnesses need not be mutual inverses.
module Reindex {X Y} (δ : X → Dim Y) where
  old : ∀ {V} (φ : Cof X) (α : Y → Dim V) → Active (pull-face δ φ) α → Active φ (α · δ)
  old φ α = FacesOf.original δ φ (world _ α)

  module Apply {L K : Set} (f : L → K) where
    private
      variable
        χ : Cof X
    shift : Cover X L χ → Cover Y K (pull-face δ χ)
    shift vacant = vacant
    shift (one l) = one (f l)
    shift (union c d) = union (shift c) (shift d)

    before : (c : Cover X L χ) (α : Y → Dim V) → ∀ p →
      pick (shift c) α p ≡ f (pick c (α · δ) (old χ α p))
    before vacant _ ()
    before (one _) _ _ = refl
    before (union c d) α (inl p) = before c α p
    before (union c d) α (inr q) = before d α q

    forward : (c : Cover X L χ) (α : Y → Dim V) → ∀ p →
      f (pick c (α · δ) p) ≡ pick (shift c) α (restrict-side δ χ (world V α) p)
    forward vacant _ ()
    forward (one _) _ _ = refl
    forward (union c d) α (inl p) = forward c α p
    forward (union c d) α (inr q) = forward d α q

points : Cof X → Face X
points (surface p) = p
points (diagonal r s) = join (meet (test r false) (test s false)) (meet (test r true) (test s true))
points (both p q) = meet (points p) (points q)
points (either p q) = join (points p) (points q)

restore : (φ : Cof X) (α : X → Dim V) → Holds (points φ) α → Active φ α
restore (surface _) α p = p
restore (diagonal r s) α (inl (p , q)) =
  trans (test-out r false α p) (sym (test-out s false α q))
restore (diagonal r s) α (inr (p , q)) =
  trans (test-out r true α p) (sym (test-out s true α q))
restore (both a b) α (p , q) = restore a α p , restore b α q
restore (either a b) α (inl p) = inl (restore a α p)
restore (either a b) α (inr q) = inr (restore b α q)

module Names {X} (eq : Decide X) where
  open Original X eq using (disjoint; post)
  private
    close : V → Dim X
    close _ = end false
    bit : Dim V → Bool
    bit (end b) = b
    bit (var _) = false
    endpoint : (α : X → Dim V) (r : Dim X) → act-dim (close · α) r ≡ end (bit (act-dim α r))
    endpoint α (end _) = refl
    endpoint α (var x) with α x
    ... | end _ = refl
    ... | var _ = refl

    restrict : (φ : Cof X) (α : X → Dim V) → Active φ α → Holds (points φ) (close · α)
    restrict (surface a) α p = post a {σ = α} close p
    restrict (diagonal r s) α p = witness (bit (act-dim α r)) (endpoint α r)
      (trans (endpoint α s) (cong end (cong bit (sym p))))
      where
        witness : ∀ b → act-dim (close · α) r ≡ end b → act-dim (close · α) s ≡ end b →
          Holds (points (diagonal r s)) (close · α)
        witness false h k = inl (test-in r false _ h , test-in s false _ k)
        witness true h k = inr (test-in r true _ h , test-in s true _ k)
    restrict (both a b) α (p , q) = restrict a α p , restrict b α q
    restrict (either a b) α (inl p) = inl (restrict a α p)
    restrict (either a b) α (inr q) = inr (restrict b α q)

  separate : (a b : Cof X) → (∀ {V} (α : X → Dim V) → Active a α → Active b α → ⊥)
    ⊎ (Σ (X → Dim X) λ α → Active a α × Active b α)
  separate a b with disjoint (points a) (points b)
  ... | inl empty = inl λ α p q → empty (close · α) (restrict a α p) (restrict b α q)
  ... | inr (α , p , q) = inr (α , restore a α p , restore b α q)

module Audit {X L : Set} (P : L → L → World X → Set) where
  Agreement : ∀ {φ ψ} → Cover X L φ → Cover X L ψ → Set₁
  Agreement {φ} {ψ} c d = ∀ {V} (α : X → Dim V) (p : Active φ α) (q : Active ψ α) →
    P (pick c α p) (pick d α q) (world V α)

  Compatible : ∀ {φ} → Cover X L φ → Set₁
  Compatible c = Agreement c c

  Conflict : ∀ {φ ψ} → Cover X L φ → Cover X L ψ → Set
  Conflict {φ} {ψ} c d = Σ (X → Dim X) λ α → Σ (Active φ α) λ p → Σ (Active ψ α) λ q →
    ¬ P (pick c α p) (pick d α q) (world X α)

  Test : Set₁
  Test = ∀ φ ψ l k → Agreement {φ} {ψ} (one l) (one k) ⊎ Conflict {φ} {ψ} (one l) (one k)

  module With (test : Test) where
    compare : ∀ {φ ψ} (c : Cover X L φ) (d : Cover X L ψ) → Agreement c d ⊎ Conflict c d
    compare vacant _ = inl λ _ ()
    compare (one _) vacant = inl λ _ _ ()
    compare {φ} {ψ} (one l) (one k) = test φ ψ l k
    compare {φ} (one l) (union c d) with compare {φ} (one l) c | compare {φ} (one l) d
    ... | inr (α , p , q , n) | _ = inr (α , p , inl q , n)
    ... | _ | inr (α , p , q , n) = inr (α , p , inr q , n)
    ... | inl left | inl right = inl λ where
      α p (inl q) → left α p q
      α p (inr q) → right α p q
    compare (union c d) e with compare c e | compare d e
    ... | inr (α , p , q , n) | _ = inr (α , inl p , q , n)
    ... | _ | inr (α , p , q , n) = inr (α , inr p , q , n)
    ... | inl left | inl right = inl λ where
      α (inl p) q → left α p q
      α (inr p) q → right α p q

    decide : ∀ {φ} (c : Cover X L φ) → Compatible c ⊎ Conflict c c
    decide c = compare c c

  -- Discharge a stable test at generic points of the intersection.
  -- A counterexample need not assign every coordinate an endpoint.
  module Generic (eq : Decide X) (stable : ∀ l k → Cases.Stable (P l k))
                 (dec : ∀ l k σ → Dec (P l k (world X σ))) where
    private
      check : Test
      check φ ψ l k with Cases.Names.Under.verify eq (both φ ψ) (P l k) (stable l k) (dec l k)
      ... | inl ok = inl λ α p q → ok (world _ α) (p , q)
      ... | inr (α , (p , q) , n) = inr (α , p , q , n)
    open With check public using (compare; decide)

  reject : ∀ {φ} (c : Cover X L φ) → Conflict c c → ¬ Compatible c
  reject c (α , p , q , n) ok = n (ok α p q)

  module Outcome {φ : Cof X} (c : Cover X L φ) where
    Valid = Compatible c
    Result = Valid ⊎ Conflict c c
    Pass : Result → Set
    Pass (inl _) = ⊤
    Pass (inr _) = ⊥
    accept : ∀ r → Pass r → Valid
    accept (inl ok) _ = ok
    accept (inr _) n = abort n
    failure : ∀ r → ¬ Pass r → Conflict c c
    failure (inl _) n = abort (n tt)
    failure (inr conflict) _ = conflict
    rejects : ∀ r → ¬ Pass r → ¬ Valid
    rejects r n = reject c (failure r n)

module Labels {X L : Set} = Audit {X} {L} (λ l k _ → l ≡ k)
open Labels public using (Agreement; Compatible; Conflict; reject; module Outcome)

module Check {X L} (eq : Decide X) (same : Decide L) where
  private
    check : Labels.Test {X} {L}
    check φ ψ l k with same l k
    ... | yes e = inl (λ _ _ _ → e)
    ... | no n with Names.separate eq φ ψ
    ...   | inl disjoint = inl (λ α p q → abort (disjoint α p q))
    ...   | inr (α , p , q) = inr (α , p , q , n)

  open Labels.With check public using (decide)
