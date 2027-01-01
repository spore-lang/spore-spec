{-# OPTIONS --safe --without-K #-}

-- Inverting a successful probe determines the value of every slot in
-- the constructor shape, including discarded fields. The residual map
-- keeps every pre-existing assignment available behind those slots.
open import Inference.Program.Syntax

module Inference.Program.Skeleton (Name : Set) where

open import Foundation
open import Evidence.Decision using (hit-injective)
open Language Name
open import Inference.Program.Match Name
open import Inference.Program.Refinement Name using (recover; module Equation; joined)

private
  _>>=_ = then-match
  variable
    p q : Pattern
    s : Side
    k : Pair
    o : FieldOrder
    x y l r l′ r′ u v : Value
    xs ys : Env

Success : Pattern → Value → Set
Success p x = Σ Env λ xs → probe p x ≡ found xs

record Shape (p : Pattern) : Set where
  constructor shape
  field
    symbolic : Value
    old : ℕ → ℕ
    supply : ∀ {x} → Success p x → ∀ (σ : ℕ → Value) → Σ (ℕ → Value) λ τ →
      (∀ i → τ (old i) ≡ σ i) × (Change.val τ symbolic ≡ x)

private
  prepend : Value → (ℕ → Value) → ℕ → Value
  prepend v σ zero = v
  prepend v σ (suc i) = σ i

  slot : Shape p
  slot = shape (neutral 0) suc λ {x} _ σ → prepend x σ , (λ _ → refl) , refl

  head-equal : ∀ {xs ys us vs : Env} → hit (x , xs , us) ≡ hit (y , ys , vs) → x ≡ y
  head-equal refl = refl

  unwrap-ok : Success (tag s p) x → Σ Value λ z → (wrap s z ≡ x) × Success p z
  unwrap-ok {s} {p} {x} (xs , h) with inspect (tag s p) x | h
  ... | unseen | ()
  ... | wrong-left | ()
  ... | wrong-right | ()
  ... | unwrap | e = _ , refl , xs , e

  pair-ok : Success (ordered o k p q) x → Σ Value λ a → Σ Value λ b → Σ Value λ u → Σ Value λ v →
    Columns.Picks o a b u v × (pack k a b ≡ x) × Success p u × Success q v
  pair-ok {o} {k} {p} {q} {x} (_ , h) with inspect (ordered o k p q) x | h
  ... | unseen | ()
  ... | is-absent | ()
  ... | members {x = a} {y = b} | e with Columns.pick o a b | e
  ...   | miss | ()
  ...   | hit (u , v , pick) | ok with joined {a = probe p u} {probe q v} ok
  ...     | xs , ys , a′ , b′ , _ = a , b , u , v , pick , refl , (xs , a′) , ys , b′

  picked : Columns.restore o l r ≡ hit (x , y) → Columns.Picks o x y l r
  picked {direct-order} refl = Columns.head
  picked {reverse-order} refl = Columns.tail
  picked {further o} {l} {pack tuple a r} h with Columns.restore o l r in e | h
  ... | miss | ()
  ... | hit (b , c) | refl = Columns.deep (picked e)

  together : Columns.Picks o x y l r → Columns.Picks o l′ r′ u v → l ≡ u → r ≡ v → (x , y) ≡ (l′ , r′)
  together h g refl refl = hit-injective (trans (sym (Columns.restored h)) (Columns.restored g))

  pair : (a : Shape p) (b : Shape q) →
    Columns.Picks o x y (Change.val (neutral ∘ Shape.old b) (Shape.symbolic a)) (Shape.symbolic b) →
    Shape (ordered o k p q)
  pair {p} {q} {o} {x} {y} {k} (shape a f h) (shape b g e) h′ = shape (pack k x y) (g ∘ f) build
    where
    build : ∀ {z} → Success (ordered o k p q) z → ∀ σ → Σ (ℕ → Value) λ υ →
      (∀ i → υ (g (f i)) ≡ σ i) × (pack k (Change.val υ x) (Change.val υ y) ≡ z)
    build ok σ with pair-ok ok
    ... | u , v , left′ , right′ , picked′ , eq , l , r with h l σ
    ...   | τ , first , a′ with e r τ
    ...     | υ , second , b′ =
      υ , (λ i → trans (second (f i)) (first i)) ,
      trans (cong (λ { (i , j) → pack k i j })
        (together (Change.remap υ h′) picked′ (trans (Rename.value g υ τ second a) a′) b′)) eq

skeleton : ∀ p → Choice (Shape p)
skeleton (annotated a p) = do
  shape x f h ← skeleton p
  hit (shape x f h)
skeleton (discard _) = hit slot
skeleton bind = hit slot
skeleton empty = hit (shape none id λ { {x} (xs , h) σ →
  σ , (λ _ → refl) , head-equal (Equation.original (recover empty x h) [] []) })
skeleton (test b) = hit (shape (flag b) id λ { {x} (xs , h) σ →
  σ , (λ _ → refl) , head-equal (Equation.original (recover (test b) x h) [] []) })
skeleton (number i) = hit (shape (lit i) id λ { {x} (xs , h) σ →
  σ , (λ _ → refl) , head-equal (Equation.original (recover (number i) x h) [] []) })
skeleton (tag s p) = do
  shape x f h ← skeleton p
  hit (shape (wrap s x) f λ ok σ →
    let v , eq , l = unwrap-ok ok
        τ , e , r = h l σ
    in τ , e , trans (cong (wrap s) r) eq)
skeleton (ordered o k p q) = do
  a ← skeleton p
  b ← skeleton q
  case a b
  where
  case : Shape p → Shape q → Choice (Shape (ordered o k p q))
  case a b with Columns.restore o (Change.val (neutral ∘ Shape.old b) (Shape.symbolic a)) (Shape.symbolic b) in e
  ... | miss = miss
  ... | hit (x , y) = hit (pair a b (picked e))
