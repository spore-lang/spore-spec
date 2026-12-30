{-# OPTIONS --safe --without-K #-}

-- Compare raw terms without constructing either normal form. A cutoff
-- is observable, but cannot establish or refute conversion.
module Inference.HeadComparison where

open import Foundation
open import Arithmetic.Natural using (_<_; _≤_; bottom; rise; unrise; ≤-refl; ≤-step; ≤-trans)
open import Evidence.Decision using (nat?)
open import Inference.Telescope nat? using (Code; ref)
open import Data.WellFounded using (Acc; below)
open import Inference.Comparison using (maximum; lower)
open import Inference.Unfolding using (Body; atom; join; call; module Definitions)
import Inference.Progress as P
import Inference.Structural as S

data Stop : Set where
  head-limit descent-limit : Stop

module Check {X : Set} (body : X → Body X) (weight : X → ℕ) where
  module D = Definitions body
  open D using (Converts; same; chain; reverse; rigid; expand; cancel)

  private
    Term = Body X
    variable
      a b c d s t : Term
      n m : ℕ

  height : Term → ℕ
  height (atom _) = 0
  height (join a b) = suc (maximum (height a) (height b))
  height (call x) = weight x

  Edge : Term → Term → Set
  Edge s t = P.Descent (height s) (height t)

  -- An arbitrary weight on requests suffices. Descent is justified
  -- by the measured weak head, never by trusting that a call shrank.
  data Head (s : Term) : Set where
    symbol : ∀ i → Converts s (atom i) → Head s
    fork : ∀ a b → Converts s (join a b) → Edge s a → Edge s b → Head s
    stuck : Head s

  private
    children : ∀ a b → (height a < height (join a b)) × (height b < height (join a b))
    children a b = let p , q = lower (height a) (height b) in rise p , rise q

  expose : ℕ → ∀ t → Head t
  expose _ (atom i) = symbol i same
  expose _ (join a b) = let p , q = children a b in fork a b same (P.direct p) (P.direct q)
  expose zero (call _) = stuck
  expose (suc k) (call x) with expose k (body x)
  ... | stuck = stuck
  ... | symbol i e = symbol i (chain (expand x) e)
  ... | fork a b e _ _ = let p , q = children a b in fork a b (chain (expand x) e)
    (P.exposed (height (join a b)) p) (P.exposed (height (join a b)) q)

  Answer : Term → Term → Set
  Answer s t = S.Answer (Converts s t) Stop

  private
    under : Converts s a → Converts t b → Answer a b → Answer s t
    under p q = S.relabel (λ h → chain p (chain h (reverse q)))
                          (λ h → chain (reverse p) (chain h q))

    combine : Answer a c → Answer b d → Answer (join a b) (join c d)
    combine (S.same l) (S.same r) = S.same (rigid l r)
    combine (S.apart h) _ = S.apart (λ e → h (fst (cancel e)))
    combine (S.same _) (S.apart h) = S.apart (λ e → h (snd (cancel e)))
    combine (S.limited r) _ = S.limited r
    combine (S.same _) (S.limited r) = S.limited r

    heads : Head s → Head t → (∀ a b → Edge s a → Edge t b → Answer a b) → Answer s t
    heads stuck _ _ = S.limited head-limit
    heads _ stuck _ = S.limited head-limit
    heads (symbol i p) (symbol j q) _ with nat? i j
    ... | yes refl = under p q (S.same same)
    ... | no bad = under p q (S.apart (λ e →
      bad (cong (λ { (ref x) → x ; _ → i }) (D.reflects D.literal D.literal e))))
    heads (symbol _ p) (fork _ _ q _ _) _ = under p q (S.apart D.disjoint)
    heads (fork _ _ p _ _) (symbol _ q) _ = under p q (S.apart (D.disjoint ∘ reverse))
    heads (fork a b p l r) (fork c d q u v) rec =
      under p q (combine (rec a c l u) (rec b d r v))

    state : ℕ → ℕ → Term → Term → P.State
    state n m s t = (n , height s) , (m , height t)

    walk : ∀ k n m s t → Acc P.Step (state n m s t) → Answer s t
    walk _ 0 0 _ _ _ = S.limited descent-limit
    walk k n@(suc _) m s t (below f) = heads (expose k s) (expose k t)
      (λ a b p q → walk k (P.next n p) (P.next m q) a b (f _ (P.descend P.left p q)))
    walk k 0 m@(suc _) s t (below f) = heads (expose k s) (expose k t)
      (λ a b p q → walk k 0 (P.next m q) a b (f _ (P.descend P.right p q)))

  compare : ∀ k n m s t → Answer s t
  compare k n m s t = walk k n m s t (P.terminates _)

  -- A caller with evidence that both terms normalize can retry any
  -- interrupted comparison with the certified trace decision.
  complete : ∀ k n m s t → D.Result s → D.Result t → Dec (Converts s t)
  complete k n m s t l r = S.resume (compare k n m s t) (λ _ → D.Compared.decide l r)

  -- A per-operand certificate follows the actual accounting at each
  -- exposed constructor. It need not be derived from a uniform bound.
  private
    Children : (ℕ → Term → Set) → ℕ → Head s → Set
    Children _ _ stuck = ⊥
    Children _ _ (symbol _ _) = ⊤
    Children F n (fork a b _ p q) = F (P.next n p) a × F (P.next n q) b

  data Safe (k : ℕ) : ℕ → Term → Set where
    safe : ∀ {n s} → 0 < n → Children (Safe k) n (expose k s) → Safe k n s

  -- A sufficient bound for both independent guards. This is a height
  -- of the derivation, not a count of all redexes in the tree.
  depth : ∀ {t v} → D._⇓_ t v → ℕ
  depth D.literal = 0
  depth (D.delta p) = suc (depth p)
  depth (D.pair p q) = suc (maximum (depth p) (depth q))

  private
    Small : ℕ → Term → Set
    Small d s = Σ Code λ v → Σ (D._⇓_ s v) λ e → depth e < d

    more : ∀ {d} → Small d s → Small (suc d) s
    more (v , p , h) = v , p , ≤-step h

    Ready : ℕ → Head s → Set
    Ready _ stuck = ⊥
    Ready _ (symbol _ _) = ⊤
    Ready d (fork a b _ _ _) = Small d a × Small d b

    absurd : ∀ {n} → n < 0 → ⊥
    absurd ()

    ready : ∀ k d {s v} (p : D._⇓_ s v) → depth p ≤ d → suc d ≤ k → Ready d (expose k s)
    ready _ _ D.literal _ _ = tt
    ready _ d (D.pair p q) h _ = let l , r = lower (depth p) (depth q)
      in (_ , p , ≤-trans (rise l) h) , (_ , q , ≤-trans (rise r) h)
    ready zero _ (D.delta _) _ u = abort (absurd u)
    ready (suc _) zero (D.delta _) h _ = abort (absurd h)
    ready (suc k) (suc d) (D.delta {x} p) h u
      with expose k (body x) | ready k d p (unrise h) (unrise u)
    ... | stuck | ()
    ... | symbol _ _ | _ = tt
    ... | fork _ _ _ _ _ | l , r = more l , more r

    combined : (p : Answer a c) (q : Answer b d) →
      S.Finished p → S.Finished q → S.Finished (combine p q)
    combined (S.limited _) _ h _ = abort h
    combined (S.same _) (S.limited _) _ h = abort h
    combined (S.apart _) _ _ _ = tt
    combined (S.same _) (S.same _) _ _ = tt
    combined (S.same _) (S.apart _) _ _ = tt

    mapped : (p : Converts s a) (q : Converts t b) (v : Answer a b) →
      S.Finished v → S.Finished (under p q v)
    mapped p q = S.relabel-finished (λ h → chain p (chain h (reverse q)))
                                   (λ h → chain (reverse p) (chain h q))

    ready-heads : ∀ k n m (x : Head s) (y : Head t)
      (rec : ∀ a b → Edge s a → Edge t b → Answer a b) →
      Children (Safe k) n x → Children (Safe k) m y →
      (∀ a b p q → Safe k (P.next n p) a → Safe k (P.next m q) b → S.Finished (rec a b p q)) →
      S.Finished (heads x y rec)
    ready-heads _ _ _ stuck _ _ h _ _ = abort h
    ready-heads _ _ _ _ stuck _ _ h _ = abort h
    ready-heads _ _ _ (symbol i p) (symbol j q) _ _ _ _ with nat? i j
    ... | yes refl = tt
    ... | no _ = tt
    ready-heads _ _ _ (symbol _ _) (fork _ _ _ _ _) _ _ _ _ = tt
    ready-heads _ _ _ (fork _ _ _ _ _) (symbol _ _) _ _ _ _ = tt
    ready-heads _ _ _ (fork a b p l r) (fork c d q u v) rec (h , i) (j , k) ok =
      mapped p q (combine (rec a c l u) (rec b d r v))
        (combined (rec a c l u) (rec b d r v) (ok a c l u h j) (ok b d r v i k))

    walk-safe : ∀ k n m s t (w : Acc P.Step (state n m s t)) →
      Safe k n s → Safe k m t → S.Finished (walk k n m s t w)
    walk-safe _ zero _ _ _ _ (safe p _) _ = abort (absurd p)
    walk-safe _ (suc _) zero _ _ _ _ (safe p _) = abort (absurd p)
    walk-safe k n@(suc _) m@(suc _) s t (below f) (safe _ h) (safe _ g) =
      ready-heads k n m (expose k s) (expose k t)
        (λ a b x y → walk k _ _ a b (f _ (P.descend P.left x y))) h g
        (λ a b x y → walk-safe k _ _ a b (f _ (P.descend P.left x y)))

    advance : ∀ {d k n} (h : Head s) → Ready d h →
      (∀ a (e : Edge s a) → Small d a → Safe k (P.next n e) a) →
      Children (Safe k) n h
    advance stuck h _ = abort h
    advance (symbol _ _) _ _ = tt
    advance (fork a b _ x y) (p , q) rec = rec a x p , rec b y q

    enough : ∀ d k n s → d ≤ k → d ≤ n → Small d s → Safe k n s
    enough zero _ _ _ _ _ (_ , _ , z) = abort (absurd z)
    enough (suc _) _ zero _ _ i _ = abort (absurd i)
    enough (suc d) k (suc n) s u i (_ , p , l) =
      safe (rise bottom) (advance {d = d} {k} {suc n} (expose k s)
        (ready k d p (unrise l) u)
        (λ a x → enough d k _ a (≤-trans (≤-step (≤-refl d)) u)
          (≤-trans (unrise i) (P.reserve n x))))

  covered : ∀ {k n m s t} → Safe k n s → Safe k m t → S.Finished (compare k n m s t)
  covered = walk-safe _ _ _ _ _ (P.terminates _)

  module Bound {s t u v} (p : D._⇓_ s u) (q : D._⇓_ t v) where
    cost = suc (maximum (depth p) (depth q))

    sufficient : ∀ k n m → cost ≤ k → cost ≤ n → cost ≤ m → S.Finished (compare k n m s t)
    sufficient k n m h l r = let i , j = lower (depth p) (depth q)
      in covered (enough cost k n s h l (_ , p , rise i)) (enough cost k m t h r (_ , q , rise j))

    decide : Dec (Converts s t)
    decide = S.finish (compare cost cost cost s t)
      (sufficient cost cost cost (≤-refl _) (≤-refl _) (≤-refl _))

private
  module Example where
    data Name : Set where
      loop grow : Name

    body : Name → Body Name
    body loop = call loop
    body grow = join (atom 1) (call grow)

    module C = Check body (λ _ → 0)

    -- The right subtrees diverge but the first field already differs.
    different = S.reject (C.compare 1 1 1
      (join (atom 1) (call loop)) (join (atom 2) (call loop))) refl

    stopped-head : S.short (C.compare 1 1 1 (call loop) (atom 0)) refl ≡ head-limit
    stopped-head = refl

    stopped-children : S.short (C.compare 1 1 1 (call grow) (call grow)) refl ≡ descent-limit
    stopped-children = refl
