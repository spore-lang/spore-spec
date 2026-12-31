{-# OPTIONS --safe --without-K #-}

-- The inverse direction of a pattern substitution. Only a discarded
-- position needs an old projection. Names consume the actual telescope,
-- and literals and constructors are supplied by the pattern itself.
open import Inference.Program.Syntax

module Inference.Program.Refinement (Name : Set) where

open import Foundation
open Language Name
open import Inference.Program.Match Name using (module Change; module Columns; probe; found)

private
  _>>=_ = then-match
  variable
    p q : Pattern
    x y : Value
    xs ys us vs : Env

-- The two unused suffixes matter. The next field may have exactly the
-- same type, and the outer scope may shadow a spelling from the pattern.
restore : Pattern → Env → Env → Choice (Value × Env × Env)
restore (annotated _ p) xs us = restore p xs us
restore (discard _) xs [] = miss
restore (discard _) xs (x ∷ us) = hit (x , xs , us)
restore bind [] us = miss
restore bind (x ∷ xs) us = hit (x , xs , us)
restore (number i) xs us = hit (lit i , xs , us)
restore (test b) xs us = hit (flag b , xs , us)
restore empty xs us = hit (none , xs , us)
restore (tag c p) xs us = do
  x , ys , vs ← restore p xs us
  hit (wrap c x , ys , vs)
restore (ordered o c p q) xs us = do
  x , ys , vs ← restore p xs us
  y , zs , ws ← restore q ys vs
  l , r ← Columns.restore o x y
  hit (pack c l r , zs , ws)

Restores : Pattern → Value → Env → Env → Set
Restores p x xs us = ∀ ρ δ → restore p (xs ++ ρ) (us ++ δ) ≡ hit (x , ρ , δ)

record Equation (p : Pattern) (x : Value) (xs : Env) : Set where
  constructor proved
  field
    projections : Env
    original : Restores p x xs projections
    later : ∀ σ → Restores p (Change.val σ x) (Change.env σ xs) (Change.env σ projections)

  -- Machine.branch pushes all the captures in front of the caller.
  -- Retesting after substitution yields precisely that prefix, and
  -- reconstructing the subject leaves the substituted caller intact.
  enter : ∀ σ ρ → probe p x ≡ found xs →
    (probe p (Change.val σ x) ≡ found (Change.env σ xs)) ×
    (restore p (Change.env σ (xs ++ ρ)) (Change.env σ projections) ≡
      hit (Change.val σ x , Change.env σ ρ , []))
  enter σ ρ success rewrite Change.append σ xs ρ =
    subst (λ r → Change.Stable σ r (probe p (Change.val σ x))) success (Change.stable σ p x) ,
    trans (cong (restore p (Change.env σ xs ++ Change.env σ ρ))
      (sym (++-unit (Change.env σ projections)))) (later σ (Change.env σ ρ) [])
open Equation

ignored : ∀ {b} → Equation (discard b) x []
ignored {x = x} = proved (x ∷ []) (λ _ _ → refl) (λ _ _ _ → refl)

bound : Equation bind x (x ∷ [])
bound = proved [] (λ _ _ → refl) (λ _ _ _ → refl)

integer-test : ∀ {i} → Equation (number i) (lit i) []
integer-test = proved [] (λ _ _ → refl) (λ _ _ _ → refl)

boolean-test : ∀ {b} → Equation (test b) (flag b) []
boolean-test = proved [] (λ _ _ → refl) (λ _ _ _ → refl)

nil-test : Equation empty none []
nil-test = proved [] (λ _ _ → refl) (λ _ _ _ → refl)

annotate : ∀ {a} → Equation p x xs → Equation (annotated a p) x xs
annotate (proved us h k) = proved us h k

wrap′ : ∀ {c} → Equation p x xs → Equation (tag c p) (wrap c x) xs
projections (wrap′ h) = projections h
original (wrap′ h) ρ δ rewrite original h ρ δ = refl
later (wrap′ h) σ ρ δ rewrite later h σ ρ δ = refl

pack′ : ∀ {o c x y l r xs ys} → Columns.Picks o x y l r → Equation p l xs → Equation q r ys →
  Equation (ordered o c p q) (pack c x y) (xs ++ ys)
projections (pack′ _ h k) = projections h ++ projections k
original (pack′ {xs = xs} {ys = ys} route h k) ρ δ
  rewrite ++-assoc xs ys ρ | ++-assoc (projections h) (projections k) δ
        | original h (ys ++ ρ) (projections k ++ δ) | original k ρ δ
        | Columns.restored route = refl
later (pack′ {xs = xs} {ys = ys} route h k) σ ρ δ
  rewrite Change.append σ xs ys | Change.append σ (projections h) (projections k)
        | ++-assoc (Change.env σ xs) (Change.env σ ys) ρ
        | ++-assoc (Change.env σ (projections h)) (Change.env σ (projections k)) δ
        | later h σ (Change.env σ ys ++ ρ) (Change.env σ (projections k) ++ δ)
        | later k σ ρ δ | Columns.restored (Change.remap σ route) = refl

-- In a local conversion check the unknown fields are still neutral.
-- Reconstruction needs only a successful test, not a closed inhabitant
-- or a logical relation for each of these fresh slots.
import Evidence.Decision as E
import Evidence.Matrix as M
open import Inference.Program.Match Name using (inspect; Inspection; Result; combine)

private
  joined : ∀ {a b xs} → combine a b ≡ found xs →
    Σ Env λ l → Σ Env λ r → (a ≡ found l) × (b ≡ found r) × (xs ≡ l ++ r)
  joined {a = found l} {found r} refl = l , r , refl , refl , refl

recover : ∀ p x {xs} → probe p x ≡ found xs → Equation p x xs
recover (annotated _ p) x h = annotate (recover p x h)
recover (discard _) _ refl = ignored
recover bind _ refl = bound
recover (number i) x h with inspect (number i) x | h
... | Inspection.unseen | ()
... | Inspection.residual {xs = ks} | e with M.present i ks | e
...   | yes _ | ()
...   | no _ | ()
recover (number i) x h | Inspection.digit {j = j} | e with E.integer? j i | e
... | yes refl | refl = integer-test
... | no _ | ()
recover (test b) x h with inspect (test b) x | h
... | Inspection.unseen | ()
... | Inspection.truth {false} {false} | refl = boolean-test
... | Inspection.truth {false} {true} | ()
... | Inspection.truth {true} {false} | ()
... | Inspection.truth {true} {true} | refl = boolean-test
recover empty x h with inspect empty x | h
... | Inspection.unseen | ()
... | Inspection.is-item | ()
... | Inspection.is-empty | refl = nil-test
recover (tag c p) x h with inspect (tag c p) x | h
... | Inspection.unseen | ()
... | Inspection.wrong-left | ()
... | Inspection.wrong-right | ()
... | Inspection.unwrap {x = y} | f = wrap′ (recover p y f)
recover (ordered o k p q) x h with inspect (ordered o k p q) x | h
... | Inspection.unseen | ()
... | Inspection.is-absent | ()
... | Inspection.members {x = a} {y = b} | e with Columns.pick o a b | e
...   | miss | ()
...   | hit (u , v , s) | ok with joined {a = probe p u} {probe q v} ok
...     | l , r , f , g , refl = pack′ s (recover p u f) (recover q v g)

-- A successful probe belongs to one lexical environment. Both the
-- symbolic opening pass and an actual machine step preserve that suffix.
record Binding : Set where
  constructor entered
  field
    pat : Pattern
    subject : Value
    prefix outer : Env
    success : probe pat subject ≡ found prefix

  rebuild = recover pat subject success
  after = λ σ → Equation.enter rebuild σ outer success

change : (ℕ → Value) → Binding → Binding
change σ b = entered pat (S.val subject) (S.env prefix) (S.env outer) (fst (after σ))
  where
  open Binding b
  module S = Change σ
