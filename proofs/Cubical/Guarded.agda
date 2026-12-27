{-# OPTIONS --safe --cubical #-}

-- Regression for the ordinary Cartesian theorem. The payload is a
-- constant presheaf of small types with a nontrivial internal loop.
-- This is not a construction of the Cartesian universe of codes.
module Cubical.Guarded where

open import Foundation hiding (map)
open import Task.Tree using (∅; Command)
open import Cartesian.Faces using (end; var; bound)
open import Cartesian.Uniform
open import Cartesian.Filling using (Box)
open import Cartesian.Coherence using (Lifts)
open import Cartesian.Container using (IsSet)
open import Cartesian.Guarded using (module Model; cut)
open import Cartesian.GuardedLimit using (module Constant)
open import Cubical.Identity using (Path; constant; map)
open import Cubical.Erasure using (Empty)
open import Cubical.Kernel using (model; module Bridge)
open import Cubical.Glue using (negation; to-path; distinct-loops)
open Box

private
  codes : Line ⊤ (lsuc lzero)
  El codes _ _ = Set
  res codes _ _ A = A

  K : Kan codes
  fill (K b) w _ = cap (box b w)
  same (K b) w = refl
  on-wall (K {r = r} {φ = φ} b) w t p =
    trans (sym (trans (side (start r w)) (attach (box b w) p))) (side t)
    where
      z = var (bound tt)
      side : ∀ s → wall (box b (fresh w)) z (extend φ w p) ≡ wall (box b w) s p
      side s = wall-res b (use s) {z} refl (extend φ w p) p
  natural (K b) f e = base-res b f

  discrete : IsSet (Command ∅)
  discrete {()} p q

module P = Constant model ∅ discrete codes

stable : Preserves P.forget K K
stable m w refl = caps m w

module Total = P.Fill K stable

whole : Kan P.C.all
whole = Total.kan

open Model model ∅ discrete
open P.C.T.Cone

Result : Set₁
Result = El P.C.all generic (end false)

ret : Set → Result
observe (ret A) zero = cut
observe (ret A) (suc _) = done , λ _ → A
truncate (ret A) zero = refl
truncate (ret A) (suc _) = refl

first : Result → Set
first c with observe c 1
... | done , k = k tt
... | delay , _ = Bool
... | request () , _

-- Observing one step reflects the distinction between these two paths.
survives : Path (constant (ret Bool)) (map ret (to-path negation)) → Empty
survives h = distinct-loops (λ i j → first (h i j))

not-set : IsSet Result → Empty
not-set h = survives (Bridge.id-set→set h _ _)

-- Loop lifting is a genuine condition on time-dependent payloads.
private
  point : ⊤ → Set
  point _ = Bool

  trivial : ∀ {x y : ⊤} (q : x ≡ y) → cong point q ≡ refl
  trivial refl = refl

not-automatic : Lifts point → Empty
not-automatic lifts with lifts tt (Bridge.path-to-id (to-path negation))
... | q , e = distinct-loops (join (trans (sym (trivial q)) e))
  where
    join : refl ≡ Bridge.path-to-id (to-path negation) → Path (constant Bool) (to-path negation)
    join h = subst (λ p → Path (Bridge.id-to-path p) (to-path negation))
                   (sym h) (Bridge.round-path (to-path negation))
