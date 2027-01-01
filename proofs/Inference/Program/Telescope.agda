{-# OPTIONS --safe --without-K #-}

-- Calling a definition uses its complete argument matrix. These lemmas
-- connect that rule to the same unary machine used for returned closures.
open import Inference.Program.Syntax

module Inference.Program.Telescope {Name : Set} (D : Language.Program Name) where

open import Foundation
open Language Name
open import Inference.Program.Machine D
open import Inference.Program.Rank D

private
  variable
    a b : Ty
    e u x : Term
    as : List Ty
    ts : List Term
    ρ ξ xs : Env
    v f : Value
    l r j h : Job
    R : Rel

Prefix : Job → Job → Set
Prefix l j = ∀ k {z} → (j ▷ k) ↝ z → (l ▷ k) ↝ z

before : Produces R j h → Prefix l j → Prefix r h → Produces R l r
before (yield v w p q z) f k = yield v w (λ c u → f c (p c u)) (λ c u → k c (q c u)) z

data Evaluated (ρ : Env) : List Ty → List Term → Env → Set where
  done′ : Evaluated ρ [] [] []
  given : Runs (run x ρ) v → Evaluated ρ as ts xs → Evaluated ρ (a ∷ as) (x ∷ ts) (v ∷ xs)

-- Local reads and applications are shared by ordinary calls, the
-- logical relation, and the descent proof for a captured callback.
load : ∀ {i ρ v} → at i ρ ≡ hit v → Runs (run (var i) ρ) v
load {i} {ρ} p k = move (cong (λ z → then-match z (λ x → hit (return x ▷ k))) p)

supply : Runs (run e ρ) f → Runs (run x ρ) v → Prefix (run (app e x) ρ) (apply f v)
supply p q k z = move refl (p _ (move refl (q _ (move refl z))))

private
  -- Each step accounts for one application, including evaluation of
  -- its argument. No permutation of the strict evaluations is used.
  feed : Evaluated ρ (a ∷ as) ts xs → ∀ e f t ξ → Runs (run e ρ) f →
    (∀ v → Prefix (apply f v) (run (bind-all as t) (v ∷ ξ))) →
    Prefix (run (apply-all e ts) ρ) (run t (push xs ξ))
  feed (given p done′) e f t ξ run-f call k z = supply run-f p k (call _ k z)
  feed {as = a ∷ as} (given {x = x} {v = v} p ps) e f t ξ run-f call =
    feed ps (app e x) (closure (bind-all as t) (v ∷ ξ)) t (v ∷ ξ)
      (λ k z → supply run-f p k (call v k (move refl z))) (λ _ _ → move refl)

invoke-body : ∀ f as b t → D f ≡ define as b t → Evaluated ρ as ts xs →
  Prefix (run (invoke f ts) ρ) (run t (push xs []))
invoke-body f [] b t eq done′ k z =
  move refl (move (cong (λ d → hit (run (body d) [] ▷ k)) eq) z)
invoke-body f (a ∷ as) b t eq ps@(given _ _) k z = move refl
  (feed ps (entry f) (global f) t [] (λ _ → move refl)
    (λ v j → move (cong (λ d → hit (run (body d) (v ∷ []) ▷ j)) eq)) k z)

-- A function taken as a value must work for every possible continuation
-- of the argument list, even if it is applied outside the defining group.
abstract-all : ∀ as b t u ρ ξ →
  (∀ {xs ys} → Values as xs ys → Computes b (run t (push xs ρ)) (run u (push ys ξ))) →
  Computes (arrows as b) (run (bind-all as t) ρ) (run (bind-all as u) ξ)
abstract-all [] b t u ρ ξ h = h no-values
abstract-all (a ∷ as) b t u ρ ξ h = yield _ _ (λ _ → move refl) (λ _ → move refl)
  (λ {x} {y} r → before (abstract-all as b t u (x ∷ ρ) (y ∷ ξ) (λ k → h (actual r k)))
    (λ _ → move refl) (λ _ → move refl))
