{-# OPTIONS --safe --without-K --two-level #-}

-- A pure recursive definition on a known List[Int] spine. The elements
-- are open local positions. No equality of their runtime values is assumed.
module Cartesian.RecursiveList where

open import Foundation
open import Cartesian.Expression using (Code; ref; _∙_; int; list; cons; nil; local)
open import Arithmetic.Natural using (_<_; _≤_; rise; bottom; ≤-refl; ≤-step; ≤-trans)
open import Data.WellFounded using (WF; module Measure)
open import Data.Dickson using (Fin; first; more)
import Data.Matrix as M
import Data.CheckClosure as CC
import Data.Decision as Check
import Data.SizeChange as SCT
open import Inference.Comparison using (maximum)
import Inference.HeadComparison as H
import Inference.Progress as P
import Inference.Unfolding as U
import Inference.Structural as S

-- The definition rebuilds a cell, even when the tail is itself a call.
-- The shape of a call result need not be a projection or empty.
Spine = List ℕ
Body = U.Body Spine

quote-code : Code → Body
quote-code = U.embed

cell : ℕ → Body → Body
cell i = U.join (quote-code (list ∙ int ∙ local i))

body : Spine → Body
body [] = quote-code (nil int)
body (i ∷ xs) = cell i (U.call xs)

module Def = U.Definitions body

-- Prove that *all* calls extracted from this body are to the tail.
-- A missed call under the left branch would leave an extra case.
private
  Tail : Spine → Spine → Set
  Tail x y = Σ ℕ λ i → x ≡ i ∷ y

  all-tails : ∀ x → Def.All (Tail x) (body x)
  all-tails [] = tt , tt , tt
  all-tails (i ∷ xs) = ((tt , tt) , tt) , i , refl

  tail-only : ∀ {x y} → Def.Calls y x → Tail x y
  tail-only {x} h = Def.member (Tail x) h (all-tails x)

  decreases : ∀ {x y} → Def.Calls y x → suc (length y) ≤ length x
  decreases {x} {y} h with tail-only {x} {y} h
  ... | _ , refl = ≤-refl _

-- Core heights: a local, Int and the function symbol are leaves.
-- The tag contains Int, and the empty record contains its tag.
-- In an item the rest dominates both the tag and the value.
height : Spine → ℕ
height xs = suc (suc (length xs))

redex : Spine → ℕ
redex xs = suc (height xs)

head : Spine → ℕ
head [] = 2
head (_ ∷ xs) = suc (maximum 1 (redex xs))

-- The exposed item contains a call to the tail. Its *whole* height
-- equals that of the redex, so even the last unit is preserved.
tail-step : ∀ i xs → P.Descent (redex (i ∷ xs)) (redex xs)
tail-step i xs = P.exposed (head (i ∷ xs)) (≤-refl _)

positive : ∀ n i xs → 0 < P.next (suc n) (tail-step i xs)
positive n i xs rewrite P.measured (≤-refl (head (i ∷ xs))) = S.retained n

-- Two independently unfolding definitions may use different inputs.
-- Every pair of tail calls is a real step, even at the last unit.
state : Spine → ℕ × ℕ
state xs = 1 , redex xs

tails : ∀ i j xs ys → P.Step (state xs , state ys) (state (i ∷ xs) , state (j ∷ ys))
tails i j xs ys = subst (λ z → P.Step z (state (i ∷ xs) , state (j ∷ ys)))
  (cong₂ (λ m n → (m , redex xs) , (n , redex ys)) (last i xs) (last j ys))
  (P.descend P.left (tail-step i xs) (tail-step j ys))
  where
  last : ∀ a l → P.next 1 (tail-step a l) ≡ 1
  last a l = P.keeps {c = redex l} {a = redex (a ∷ l)} (≤-refl (head (a ∷ l))) (≤-refl _)

private
  rank : Spine → P.State
  rank xs = state xs , state xs

  follows : ∀ {x y} → Def.Calls y x → P.Step (rank y) (rank x)
  follows {x} {xs} h with tail-only {x} {xs} h
  ... | i , refl = tails i i xs xs

terminates : WF Def.Calls
terminates = Measure.sound {R = Def.Calls} rank follows P.terminates

rule : Spine → S.Rule
rule xs = P.policy (redex xs) (head xs)

module Direct = H.Check body redex

edge : M.Grade → CC.Table 1 1
edge g _ _ = M.cons (M.cons g M.nil) M.nil ∷ []

module Flow (g : M.Grade) (passes : Check.accepts (CC.Verify.verify (edge g)) ≡ true) where
  private
    graph = CC.Verify.extract (edge g) passes
    module CheckCalls = SCT.Sound.Calls graph (λ (_ : Spine) → first) (λ xs _ → length xs)
      (first ∷ []) (λ _ → here)

    obeys : ∀ {x y} → Def.Calls y x → M.Obeys (M.cons (M.cons g M.nil) M.nil)
      (λ _ → length x) (λ _ → length y)
    obeys h first first M.known = ≤-trans (≤-step (≤-refl _)) (decreases h)
    obeys h first first M.forget = ≤-trans (≤-step (≤-refl _)) (decreases h)
    obeys h first first M.decrease = decreases h
    obeys h first (more ())
    obeys h (more ())

  accepted : WF Def.Calls
  accepted = CheckCalls.checked Def.Calls (λ h → _ , here , obeys h)

  -- The graph and conversion guard govern the same calls and compute
  -- the same value, without equating their accessibility witnesses.
  agrees : ∀ xs → S.value (fst (Def.run rule xs (accepted xs))) ≡ S.value (fst (Def.run rule xs (terminates xs)))
  agrees xs = Def.agrees rule rule xs (accepted xs) (terminates xs)

encode : Spine → Code
encode [] = nil int
encode (i ∷ xs) = cons int (local i) (encode xs)

open Def using (_⇓_; literal; pair; delta; quoted)

copy : ∀ xs → U.call xs ⇓ encode xs
copy [] = delta (quoted (nil int))
copy (i ∷ xs) = delta (pair (quoted (list ∙ int ∙ local i)) (copy xs))

-- The live checker needs one equation per weak head. Its two counters
-- stay positive for arbitrary finite spines. The same argument applies
-- to two recursive sides or to a call compared with a literal.
private
  literal-safe : ∀ n t → 0 < n → Direct.Safe 1 n (quote-code t)
  literal-safe _ (ref _) h = Direct.safe h tt
  literal-safe (suc n) (u ∙ v) h = Direct.safe h (literal-safe _ u h , literal-safe _ v h)

  copy-safe : ∀ n xs → 0 < n → Direct.Safe 1 n (U.call xs)
  copy-safe (suc n) [] h = Direct.safe h (Direct.safe pos tt , literal-safe _ (list ∙ int) pos)
    where
    pos = S.retained n
  copy-safe (suc n) (i ∷ xs) h = Direct.safe h
    (literal-safe _ (list ∙ int ∙ local i) (positive n i xs) , copy-safe _ xs (positive n i xs))

module Both (xs ys : Spine) where
  check : ℕ → Direct.Answer (U.call xs) (U.call ys)
  check n = Direct.compare 1 n n (U.call xs) (U.call ys)

  covers : ∀ n → S.Finished (check (suc n))
  covers n = Direct.covered (copy-safe (suc n) xs (rise bottom)) (copy-safe (suc n) ys (rise bottom))

  decide : Dec (Def.Converts (U.call xs) (U.call ys))
  decide = S.finish (check 1) (covers 0)

module Compare (xs ys : Spine) where
  check : ℕ → Direct.Answer (U.call xs) (quote-code (encode ys))
  check n = Direct.compare 1 n n (U.call xs) (quote-code (encode ys))

  covers : ∀ n → S.Finished (check (suc n))
  covers n = Direct.covered (copy-safe (suc n) xs (rise bottom)) (literal-safe (suc n) (encode ys) (rise bottom))

  decide : Dec (Def.Converts (U.call xs) (quote-code (encode ys)))
  decide = S.finish (check 1) (covers 0)

  reflects : Def.Converts (U.call xs) (quote-code (encode ys)) → encode xs ≡ encode ys
  reflects = Def.reflects (copy xs) (quoted (encode ys))

  same : encode xs ≡ encode ys → Def.Converts (U.call xs) (quote-code (encode ys))
  same = Def.common (copy xs) (quoted (encode ys))

-- Substituting for the original integer positions preserves the full
-- recursive computation. Each substitution may identify two locals.
module Rename (σ : ℕ → ℕ) where
  private
    rename : ℕ → ℕ
    rename (suc (suc (suc (suc (suc i))))) = 5 + σ i
    rename i = i

    module Sub = U.Substitute body body (U.atom ∘ rename) (map σ)

    equation : ∀ xs → Def.Converts (Sub.act (body xs)) (body (map σ xs))
    equation [] = Def.same
    equation (_ ∷ _) = Def.same

  module Preservation = Sub.Compatible equation
  open Preservation public using (stable)
  module Positions = Preservation.Evaluation (ref ∘ rename)
  open Positions.Total (λ i → literal) terminates terminates rule rule public using (after)

-- The observer emits the heights of every actual input and its
-- reduct, down to the final empty case, in order.
sizes : Spine → List (ℕ × ℕ)
sizes [] = (redex [] , head []) ∷ []
sizes (i ∷ xs) = (redex (i ∷ xs) , head (i ∷ xs)) ∷ sizes xs

data NonGrowing : List (ℕ × ℕ) → Set where
  done : NonGrowing []
  step : ∀ {a b hs} → b ≤ a → NonGrowing hs → NonGrowing ((a , b) ∷ hs)

measured : ∀ xs → NonGrowing (sizes xs)
measured [] = step (≤-step (≤-refl 2)) done
measured (_ ∷ xs) = step (≤-refl _) (measured xs)

-- These are the two input counters at the actual comparisons observed
-- by Rust. The literal side descends unchanged. The call side must
-- retain a positive allowance all the way to the empty clause.
schedule : ℕ → ℕ → Spine → List (ℕ × ℕ)
schedule n m [] = (n , m) ∷ []
schedule n m (i ∷ xs) = (n , m) ∷ schedule (P.next n (tail-step i xs)) (S.remaining S.original m) xs

data Live (m : ℕ) : List (ℕ × ℕ) → Set where
  end : Live m []
  active : ∀ {n vs} → 0 < n → Live m vs → Live m ((n , m) ∷ vs)

live : ∀ n m xs → 0 < n → Live m (schedule n m xs)
live n m [] p = active p end
live (suc n) m (i ∷ xs) p = active p (live _ m xs (positive n i xs))

-- A successful comparison for the two endpoints alone is not enough
-- to validate refl(z). The observer also checks the actual witness and
-- the independently reduced spine read from the original caller.
module Observed (g : M.Grade) (ok : Check.accepts (CC.Verify.verify (edge g)) ≡ true)
    (xs ys zs : Spine) where
  module Graph = Flow g ok
  module Endpoints = Compare xs ys
  module Witness = Compare xs zs

  measures : ∀ hs → sizes xs ≡ hs → NonGrowing hs
  measures hs eq = subst NonGrowing eq (measured xs)

  steps : ∀ n vs → ¬ (n ≡ 0) → schedule n n xs ≡ vs → Live n vs
  steps zero _ positive _ = abort (positive refl)
  steps (suc n) vs _ eq = subst (Live (suc n)) eq (live (suc n) (suc n) xs (rise bottom))

  evaluates : ∀ result → encode xs ≡ encode result →
    S.value (fst (Def.run rule xs (Graph.accepted xs))) ≡ encode result
  evaluates result eq = trans (Graph.agrees xs)
    (trans (Def.unique (snd (Def.run rule xs (terminates xs))) (copy xs)) eq)

  Claim = (encode xs ≡ encode ys) × (encode ys ≡ encode zs)

  -- Each weak head needs exactly one defining equation. Compare the
  -- raw call to its literal target before consulting any evaluation.
  reject : ∀ n → S.outcome (Endpoints.check n) ≡ S.distinct → ¬ Claim
  reject n p h = S.reject (Endpoints.check n) p (Endpoints.same (fst h))

  verify : ∀ n → S.outcome (Endpoints.check n) ≡ S.equal →
    S.outcome (Witness.check n) ≡ S.equal → Claim
  verify n p q = let e = Endpoints.reflects (S.accept (Endpoints.check n) p)
                     f = Witness.reflects (S.accept (Witness.check n) q)
                 in e , trans (sym e) f

private
  -- A non-decreasing self-edge must never certify a recursive definition.
  rejected : Check.accepts (CC.Verify.verify (edge M.weak)) ≡ false
  rejected = refl

  absent : Check.accepts (CC.Verify.verify (edge M.unknown)) ≡ false
  absent = refl

  module Example = Observed M.strong refl (0 ∷ 1 ∷ []) (0 ∷ 1 ∷ []) (0 ∷ 1 ∷ [])
  good = Example.verify 1 refl refl
  computes = Example.evaluates (0 ∷ 1 ∷ []) refl

  module Bad = Compare (0 ∷ 1 ∷ []) (0 ∷ 0 ∷ [])
  different = S.reject (Bad.check 1) refl

  module Swap = Rename (λ i → suc i)
  open-result = Swap.after (U.call (0 ∷ 1 ∷ []))
