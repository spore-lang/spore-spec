{-# OPTIONS --safe --without-K #-}

-- Use the existing conversion relation. A delta equation exposes
-- exactly one transition. Only a final data value emits a rigid tree.
open import Inference.Program.Syntax

module Inference.Program.Conversion {Name : Set} (D : Language.Program Name) where

open import Foundation
open Language Name
open import Inference.Program.Machine D using (State; _▷_; return; run; select; guards; apply; transparent; module Dynamics)
open import Inference.Program.Readback Name
import Inference.Program.Substitution as Sub
import Inference.Unfolding as U
import Inference.HeadComparison as H

module Equations (lookup-body : Name → Choice Term) where
  open Dynamics lookup-body

  private
    variable
      s t : State
      v w : Value
      a b : Code

    final : State → Choice Code
    final (return v ▷ []) = read v
    final _ = miss

    -- A blocked test has no data observation. Its equation is reflexive,
    -- so no finite derivation can unfold it into a rigid mismatch.
    equation : State → Choice State → Choice Code → U.Body State
    equation _ (hit t) _ = U.call t
    equation _ miss (hit a) = U.embed a
    equation s miss miss = U.call s

  unfold : State → U.Body State
  unfold s = equation s (step s) (final s)

  module Def = U.Definitions unfold
  module Compare = H.Check unfold (λ _ → 0)
  open Def using (_⇓_; Converts; delta; quoted)

  data Observes (s : State) (a : Code) : Set where
    result′ : ∀ {v} → s ↝ (return v ▷ []) → read v ≡ hit a → Observes s a

  forward : Observes s a → U.call s ⇓ a
  forward (result′ stop p) = delta (subst (_⇓ _) (sym (cong (equation _ miss) p)) (quoted _))
  forward (result′ (move {s} p k) q) =
    delta (subst (_⇓ _) (sym (cong (λ u → equation s u (final s)) p)) (forward (result′ k q)))

  private
    at-end : final s ≡ hit a → Observes s a
    at-end {return v ▷ []} p = result′ stop p
    at-end {return v ▷ _ ∷ _} ()
    at-end {run _ _ ▷ _} ()
    at-end {select _ ▷ _} ()
    at-end {guards _ _ _ _ ▷ _} ()
    at-end {apply _ _ ▷ _} ()

  backward : U.call s ⇓ a → Observes s a
  backward {s} (delta e) with step s in p | final s in q
  ... | miss | hit b = subst (Observes s) (Def.unique (quoted b) e) (at-end q)
  ... | miss | miss = backward e
  ... | hit t | _ with backward e
  ...   | result′ k r = result′ (move p k) r

  -- Equality of first-order outputs is both sufficient and necessary.
  -- A caller with data endpoints can also decide conversion with the
  -- certified head/descent budget from the existing comparison proof.
  module Endpoints (p : s ↝ (return v ▷ [])) (q : t ↝ (return w ▷ []))
      (l : read v ≡ hit a) (r : read w ≡ hit b) where
    lhs = forward (result′ p l)
    rhs = forward (result′ q r)

    module Bound = Compare.Bound lhs rhs

    decide : Dec (Converts (U.call s) (U.call t))
    decide = Bound.decide

    reflects : Converts (U.call s) (U.call t) → v ≡ w
    reflects e = faithful {v} {w} l r (Def.reflects lhs rhs e)

    agrees : v ≡ w → Converts (U.call s) (U.call t)
    agrees e = Def.common lhs rhs (inj (trans (sym l) (trans (cong read e) r)))

  -- A conversion of calls is exactly a pair of traces to one state.
  -- Intermediate rigid bodies need not decode to machine states. Once
  -- a chain reaches them from a call, it already carries a data result.
  private
    Rigid : U.Body State → Set
    Rigid (U.call _) = ⊥
    Rigid _ = ⊤

    data Route : U.Body State → U.Body State → Set where
      traces : Meet s t → Route (U.call s) (U.call t)
      shared : ∀ {x y} → x ⇓ a → y ⇓ a → Route x y
      trees : ∀ {x y} → Rigid x → Rigid y → Route x y

    invert : ∀ {x y} → Route x y → Route y x
    invert (traces (meet p q)) = traces (meet q p)
    invert (shared p q) = shared q p
    invert (trees p q) = trees q p

    compose : ∀ {x y z} → Converts x y → Converts y z → Route x y → Route y z → Route x z
    compose _ g (shared p q) _ = shared p (fst (Def.transports g) q)
    compose f _ _ (shared p q) = shared (snd (Def.transports f) p) q
    compose _ _ (traces p) (traces q) = traces (connect p q)
    compose _ _ (traces _) (trees () _)
    compose _ _ (trees _ ()) (traces _)
    compose _ _ (trees p _) (trees _ q) = trees p q

    route : ∀ {x y} → Converts x y → Route x y
    route (Def.same {U.call s}) = traces (meet stop stop)
    route (Def.same {U.atom _}) = trees tt tt
    route (Def.same {U.join _ _}) = trees tt tt
    route (Def.reverse e) = invert (route e)
    route (Def.chain f g) = compose f g (route f) (route g)
    route (Def.rigid _ _) = trees tt tt
    route (Def.expand s) with step s in p | final s in q
    ... | hit t | _ = traces (meet (move p stop) stop)
    ... | miss | miss = traces (meet stop stop)
    ... | miss | hit a = shared (forward (at-end q)) (quoted a)

    data-meet : U.call s ⇓ a → U.call t ⇓ a → Meet s t
    data-meet p q with backward p | backward q
    ... | result′ {v} l x | result′ {w} r y with faithful {v} {w} x y refl
    ...   | refl = meet l r

    along : s ↝ t → Converts (U.call s) (U.call t)
    along stop = Def.same
    along (move {s} p k) = Def.chain
      (subst (Converts (U.call s)) (cong (λ u → equation s u (final s)) p) (Def.expand s))
      (along k)

  meeting : Converts (U.call s) (U.call t) → Meet s t
  meeting e with route e
  ... | traces h = h
  ... | shared p q = data-meet p q
  ... | trees () _

  via : Meet s t → Converts (U.call s) (U.call t)
  via (meet p q) = Def.chain (along p) (Def.reverse (along q))

  -- Both reductions can continue under any common target stack,
  -- even if substitution unblocks a probe before reaching data.
  within : ∀ σ k → Converts (U.call s) (U.call t) →
    Converts (U.call (Sub.plug D σ k s)) (U.call (Sub.plug D σ k t))
  within σ k e with meeting e
  ... | meet p q = via (meet (Sub.Changing.under D σ lookup-body k p) (Sub.Changing.under D σ lookup-body k q))

  preserve : ∀ σ → Converts (U.call s) (U.call t) →
    Converts (U.call (Sub.act D σ s)) (U.call (Sub.act D σ t))
  preserve σ = within σ []

  reaches : ∀ {u} → Converts (U.call s) (U.call t) → t ↝ u → step u ≡ miss → s ↝ u
  reaches e z h with meeting e
  ... | meet p q = follow p (remaining q z h)

  continue : Converts (U.call s) (U.call t) → t ↝ (return v ▷ []) → s ↝ (return v ▷ [])
  continue e z = reaches e z refl

  diverges : Converts (U.call s) (U.call t) → Diverges s → Diverges t
  diverges e d u h p = d u h (reaches e p h)

open Equations transparent public
