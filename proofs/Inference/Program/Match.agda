{-# OPTIONS --safe --without-K #-}

-- Only a definite failure grants permission to try the next row.
-- The result of a successful match is a simultaneous substitution.
open import Inference.Program.Syntax

module Inference.Program.Match (Name : Set) where

open import Foundation
open Language Name
import Inference.Program.Fields as F
module Columns = F.Values Name
import Evidence.Matrix as M

data Result : Set where
  blocked failed : Result
  found : Env → Result

-- Keep the left-to-right stopping discipline of nested field tests.
combine : Result → Result → Result
combine blocked _ = blocked
combine failed _ = failed
combine (found _) blocked = blocked
combine (found _) failed = failed
combine (found a) (found b) = found (a ++ b)

-- Classify the observable heads once. The same evidence drives
-- reduction, substitution and the simulation of demand. In particular
-- an unknown head must never act as a failed constructor comparison.
data Inspection : Pattern → Value → Set where
  digit : ∀ {i j} → Inspection (number i) (lit j)
  residual : ∀ {i xs j} → Inspection (number i) (other xs j)
  truth : ∀ {b c} → Inspection (test b) (flag c)
  is-empty : Inspection empty none
  is-item : ∀ {x y} → Inspection empty (pack item x y)
  is-absent : ∀ {o p q} → Inspection (ordered o item p q) none
  members : ∀ {o p q k x y} → Inspection (ordered o k p q) (pack k x y)
  unwrap : ∀ {s p x} → Inspection (tag s p) (wrap s x)
  wrong-left : ∀ {p x} → Inspection (tag left p) (wrap right x)
  wrong-right : ∀ {p x} → Inspection (tag right p) (wrap left x)
  unseen : ∀ {p v} → Inspection p v

inspect : ∀ p v → Inspection p v
inspect (number _) (lit _) = digit
inspect (number _) (other _ _) = residual
inspect (test _) (flag _) = truth
inspect empty none = is-empty
inspect empty (pack item _ _) = is-item
inspect (ordered _ item _ _) none = is-absent
inspect (ordered _ item _ _) (pack item _ _) = members
inspect (ordered _ tuple _ _) (pack tuple _ _) = members
inspect (tag left _) (wrap left _) = unwrap
inspect (tag right _) (wrap right _) = unwrap
inspect (tag left _) (wrap right _) = wrong-left
inspect (tag right _) (wrap left _) = wrong-right
inspect _ _ = unseen

literal-result : Bool → Result
literal-result false = failed
literal-result true = found []

except : List ℤ → ℤ → Result
except xs i with M.present i xs
... | yes _ = failed
... | no _ = blocked

apply-fields : ∀ o x y → (Value → Value → Result) → Result
apply-fields o x y f with Columns.pick o x y
... | miss = blocked
... | hit (l , r , _) = f l r

outcome : ∀ {p v} → Inspection p v → (Value → Value → Result) → Result
outcome (digit {i} {j}) _ = literal-result (M.matches (M.int i) j)
outcome (residual {i} {xs}) _ = except xs i
outcome (truth {b} {c}) _ = literal-result (M.matches (M.bool b) c)
outcome is-empty _ = found []
outcome is-item _ = failed
outcome is-absent _ = failed
outcome (members {o} {x = x} {y = y}) f = apply-fields o x y f
outcome (unwrap {x = x}) f = f x none
outcome wrong-left _ = failed
outcome wrong-right _ = failed
outcome unseen _ = blocked

atomic : Pattern → Value → Result
atomic p v = outcome (inspect p v) λ _ _ → found []

-- An assignment only instantiates a residual slot with an integer
-- outside its support. All other assignments preserve the restriction.
restrict : List ℤ → Value → Value
restrict xs (neutral i) = other xs i
restrict xs (lit j) with M.present j xs
... | no _ = lit j
... | yes _ = other xs 0
restrict xs _ = other xs 0

probe : Pattern → Value → Result
probe (annotated _ p) v = probe p v
probe (discard _) _ = found []
probe bind x = found (x ∷ [])
probe (ordered o k p q) v = outcome (inspect (ordered o k p q) v) λ x y → combine (probe p x) (probe q y)
probe (tag k p) v = outcome (inspect (tag k p) v) λ x _ → probe p x
probe empty v = atomic empty v
probe (number i) v = atomic (number i) v
probe (test b) v = atomic (test b) v

-- The source code in a closure stays fixed. Substitute in its captured
-- environment, including aliased and higher-order actual arguments.
-- Refining a fresh variable and renaming an already restricted slot
-- are distinct operations. Ordinary substitution acts on both alike.
module Transform (σ reserved : ℕ → Value) where
  mutual
    val : Value → Value
    val (neutral i) = σ i
    val (other xs i) = restrict xs (reserved i)
    val (lit i) = lit i
    val (flag b) = flag b
    val one = one
    val none = none
    val (pack k a b) = pack k (val a) (val b)
    val (wrap k a) = wrap k (val a)
    val (closure t ρ) = closure t (env ρ)
    val (global f) = global f

    env : Env → Env
    env [] = []
    env (x ∷ xs) = val x ∷ env xs

  remap : ∀ {o x y l r} → Columns.Picks o x y l r →
    Columns.Picks o (val x) (val y) (val l) (val r)
  remap Columns.head = Columns.head
  remap Columns.tail = Columns.tail
  remap (Columns.deep p) = Columns.deep (remap p)

  append : ∀ xs ys → env (xs ++ ys) ≡ env xs ++ env ys
  append [] ys = refl
  append (x ∷ xs) ys = cong (val x ∷_) (append xs ys)

  Stable : Result → Result → Set
  Stable blocked _ = ⊤
  Stable failed r = r ≡ failed
  Stable (found xs) r = r ≡ found (env xs)

  private
    together : ∀ a b c d → Stable a c → Stable b d → Stable (combine a b) (combine c d)
    together blocked _ _ _ _ _ = tt
    together failed _ _ _ refl _ = refl
    together (found _) blocked _ _ _ _ = tt
    together (found _) failed _ _ refl refl = refl
    together (found x) (found y) _ _ refl refl = cong found (sym (append x y))

    excluded : ∀ i xs → At i xs → except xs i ≡ failed
    excluded i xs h with M.present i xs
    ... | yes _ = refl
    ... | no k = abort (k h)

    avoid : ∀ i xs x {g} → At i xs → outcome (inspect (number i) (restrict xs x)) g ≡ failed
    avoid i xs (lit j) h with M.present j xs
    ... | no absent rewrite M.outside absent h = refl
    ... | yes _ with M.present i xs
    ...   | yes _ = refl
    ...   | no k = abort (k h)
    avoid i xs (neutral _) h with M.present i xs
    ... | yes _ = refl
    ... | no k = abort (k h)
    avoid i xs (other _ _) h = excluded i xs h
    avoid i xs (flag _) h = excluded i xs h
    avoid i xs one h = excluded i xs h
    avoid i xs none h = excluded i xs h
    avoid i xs (pack _ _ _) h = excluded i xs h
    avoid i xs (wrap _ _) h = excluded i xs h
    avoid i xs (global _) h = excluded i xs h
    avoid i xs (closure _ _) h = excluded i xs h

    identical : ∀ b → Stable (literal-result b) (literal-result b)
    identical true = refl
    identical false = refl

    reselect : ∀ o x y {f g} → (∀ l r → Stable (f l r) (g (val l) (val r))) →
      Stable (apply-fields o x y f) (apply-fields o (val x) (val y) g)
    reselect o x y h with Columns.pick o x y
    ... | miss = tt
    ... | hit (l , r , p) rewrite Columns.picked (remap p) = h l r

    observed : ∀ {p v} (i : Inspection p v) {f g} →
      (∀ x y → Stable (f x y) (g (val x) (val y))) →
      Stable (outcome i f) (outcome (inspect p (val v)) g)
    observed (digit {i} {j}) _ = identical (M.matches (M.int i) j)
    observed (residual {i} {xs} {j}) _ with M.present i xs
    ... | yes p = avoid i xs (reserved j) p
    ... | no _ = tt
    observed (truth {b} {c}) _ = identical (M.matches (M.bool b) c)
    observed is-empty _ = refl
    observed is-item _ = refl
    observed is-absent _ = refl
    observed (members {o} {k = item} {x} {y}) h = reselect o x y h
    observed (members {o} {k = tuple} {x} {y}) h = reselect o x y h
    observed (unwrap {s = left}) h = h _ none
    observed (unwrap {s = right}) h = h _ none
    observed wrong-left _ = refl
    observed wrong-right _ = refl
    observed unseen _ = tt

    atom : ∀ p v → Stable (atomic p v) (atomic p (val v))
    atom p v = observed (inspect p v) {λ _ _ → found []} {λ _ _ → found []} (λ _ _ → refl)

  stable : ∀ p x → Stable (probe p x) (probe p (val x))
  stable (annotated _ p) v = stable p v
  stable (discard _) _ = refl
  stable bind _ = refl
  stable (ordered o k p q) v =
    observed (inspect (ordered o k p q) v) {λ x y → combine (probe p x) (probe q y)}
      {λ x y → combine (probe p x) (probe q y)}
      (λ x y → together (probe p x) (probe q y) (probe p (val x)) (probe q (val y)) (stable p x) (stable q y))
  stable (tag k p) v = observed (inspect (tag k p) v) {λ x _ → probe p x} {λ x _ → probe p x} (λ x _ → stable p x)
  stable empty v = atom empty v
  stable (number i) v = atom (number i) v
  stable (test b) v = atom (test b) v

module Change (σ : ℕ → Value) = Transform σ σ

-- A new assignment factors an old one through a refinement of its
-- free slots and a renaming of the remaining constrained slots.
module Via (fill : ℕ → Value) (f : ℕ → ℕ) (τ σ : ℕ → Value)
    (p : ∀ i → Change.val τ (fill i) ≡ σ i) (e : ∀ i → τ (f i) ≡ σ i) where
  module R = Transform fill (neutral ∘ f)
  module T = Change τ
  module S = Change σ

  mutual
    value : ∀ x → T.val (R.val x) ≡ S.val x
    value (neutral i) = p i
    value (other xs i) = cong (restrict xs) (e i)
    value (lit _) = refl
    value (flag _) = refl
    value one = refl
    value none = refl
    value (pack k x y) = cong₂ (pack k) (value x) (value y)
    value (wrap k x) = cong (wrap k) (value x)
    value (global _) = refl
    value (closure b ρ) = cong (closure b) (environment ρ)

    environment : ∀ ρ → T.env (R.env ρ) ≡ S.env ρ
    environment [] = refl
    environment (x ∷ ρ) = cong₂ _∷_ (value x) (environment ρ)

module Rename (f : ℕ → ℕ) (τ σ : ℕ → Value) (p : ∀ i → τ (f i) ≡ σ i) =
  Via (neutral ∘ f) f τ σ p p
