{-# OPTIONS --safe --without-K #-}

-- The previously checked applications are a terminating instance
-- of the same definition evaluator as the recursive fragment.
module Inference.Resolved where

open import Foundation
open import Evidence.Decision using (nat?)
open import Inference.Telescope nat? using (Code; ref; _∙_; program; use; empty; hit; miss; inj; lookup)
open import Data.WellFounded using (Acc; WF)
open import Arithmetic.Natural using (_≤_; ≤-refl)
open import Inference.Comparison using (maximum)
import Inference.HeadComparison as H
open import Inference.Structural public
import Inference.Conversion as C
import Inference.Unfolding as U

-- Retain the original call and argument tree in the index. Only its
-- selected argument needs to be evaluated here. ExpressionTrace has
-- already checked the discarded arguments independently.
data Ready : C.Term → Set where
  at-name : ∀ i → Ready (C.name i)
  apply : ∀ {l r} → Ready l → Ready r → Ready (C._·_ l r)
  construct : ∀ {c f t xs} → Ready t → Ready (C.delta c (program f empty) t xs)
  project : ∀ {c f t xs i x} → lookup i xs ≡ hit x → Ready x →
    Ready (C.delta c (program f (use i)) t xs)

Request = Σ C.Term Ready

body : Request → U.Body Request
body (_ , at-name i) = U.atom i
body (_ , apply l r) = U.join (U.call (_ , l)) (U.call (_ , r))
body (_ , construct t) = U.join (U.atom 0) (U.call (_ , t))
body (_ , project _ x) = U.call (_ , x)

-- Compute the height of the original application, including unused
-- arguments. Never take a weight from the reported normal form.
private
  mutual
    height : C.Term → ℕ
    height (C.name _) = 0
    height (C._·_ x y) = suc (maximum (height x) (height y))
    height (C.delta _ _ t xs) = suc (maximum (height t) (arguments xs))

    arguments : List C.Term → ℕ
    arguments [] = 0
    arguments (x ∷ xs) = maximum (height x) (arguments xs)

module Def = U.Definitions body
module Direct = H.Check body (height ∘ fst)

-- The extra requests for a name or a rigid application record
-- structural descent only. They do not unfold a definition.
rule : Request → Rule
rule (_ , at-name _) = original
rule (_ , apply _ _) = original
rule (_ , construct _) = expanded
rule (_ , project _ _) = expanded

private
  access : ∀ {t} (r : Ready t) → Acc Def.Calls (t , r)
  access r@(at-name _) = Def.accessible (_ , r) tt
  access r@(apply l m) = Def.accessible (_ , r) (access l , access m)
  access r@(construct t) = Def.accessible (_ , r) (tt , access t)
  access r@(project _ x) = Def.accessible (_ , r) (access x)

terminates : WF Def.Calls
terminates (_ , r) = access r

module Checked = Def.Total terminates rule

private
  open Def using (_⇓_; delta; literal; pair)
  Compiled : C.Term → Code → Set
  Compiled t v = Σ (Ready t) λ r → U.call (t , r) ⇓ v

mutual
  compile : ∀ t {v} → C.normal t ≡ hit v → Compiled t v
  compile (C.name i) e = at-name i , subst (U.call (_ , at-name i) ⇓_) (inj e) (delta literal)
  compile (C._·_ l r) h with C.normal l in p | C.normal r in q | h
  ... | miss | _ | ()
  ... | hit _ | miss | ()
  ... | hit _ | hit _ | e = let x , a = compile l p
                                y , b = compile r q
                                z = apply x y
                            in z , subst (U.call (_ , z) ⇓_) (inj e) (delta (pair a b))
  compile (C.delta c (program f empty) t xs) h with C.normal t in p | h
  ... | miss | ()
  ... | hit _ | e = let x , a = compile t p
                        z = construct {c} {f} {t} {xs} x
                    in z , subst (U.call (_ , z) ⇓_) (inj e) (delta (pair literal a))
  compile (C.delta c (program f (use i)) t xs) h =
    let _ , valid , r , e = pick i xs h in project valid r , delta e

  pick : ∀ i xs {v} → C.select i xs ≡ hit v →
    Σ C.Term λ x → (lookup i xs ≡ hit x) × Compiled x v
  pick _ [] ()
  pick zero (x ∷ _) h = x , refl , compile x h
  pick (suc i) (_ ∷ xs) h = pick i xs h

-- The operational comparison works on this request, never on the
-- asserted value in a call observation.
input : ∀ t {v} → C.normal t ≡ hit v → U.Body Request
input t h = U.call (t , fst (compile t h))

work : ∀ t {v} → C.normal t ≡ hit v → ℕ
work t h = cost (fst (Checked.evaluate (input t h)))

module Compare {x y u v} (p : C.normal x ≡ hit u) (q : C.normal y ≡ hit v) where
  private
    module E = C.Compare {x} {y} p q
    l = snd (compile x p)
    r = snd (compile y q)
    module Engine = Checked.Compare (input x p) (input y q)

  -- The source and general unfolding relations imply one another.
  forward : C._≈_ x y → Def.Converts (input x p) (input y q)
  forward h = Def.common l r (E.reflects h)

  backward : Def.Converts (input x p) (input y q) → C._≈_ x y
  backward h = E.complete (Def.reflects l r h)

  open Engine public using (bound; enough)

  check : ∀ n → Verdict (C._≈_ x y) (enough n n)
  check n = relabel backward forward (Engine.check n)

  -- Both schedules decide the same relation on the original terms.
  -- The live one starts from their requests and unfolds only on demand.
  module Bound = Direct.Bound l r

  direct : ∀ k n → Answer (C._≈_ x y) H.Stop
  direct k n = relabel backward forward (Direct.compare k n n (input x p) (input y q))

  finishes : ∀ k n → Bound.cost ≤ k → Bound.cost ≤ n → Finished (direct k n)
  finishes k n h c = relabel-finished backward forward _ (Bound.sufficient k n n h c c)

  decide : Dec (C._≈_ x y)
  decide = finish (direct Bound.cost Bound.cost) (finishes _ _ (≤-refl _) (≤-refl _))
