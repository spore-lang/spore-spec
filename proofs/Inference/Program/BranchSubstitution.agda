{-# OPTIONS --safe --without-K #-}

-- A later substitution may identify fields and change the data in
-- every label. It preserves the constructor of a returned sum, hence
-- which row runs and which subsequent calls actually take place.
open import Foundation
open import Evidence.Decision using (Choice; miss; hit)
open import Inference.Program.Branch
open import Inference.Program.BranchRun
open import Inference.Program.Operands
open import Inference.Program.OperandSubstitution using (spine-map; module Map)

module Inference.Program.BranchSubstitution {ℓ k} {X : Set ℓ} {Y : Set k}
    {L M : Set} (d : X) (e : Y) (r : X → Y) (base : r d ≡ e) (rename : L → M)
    (s : Signature) (mode : Mode) where

module S = Map {d = d} {e = e} r base
private
  module A = Run d s mode
  module B = Run e s mode
  variable
    T : Set
    b : Code T

event : Event L X → Event M Y
event (enter l) = enter (rename l)
event (child ps y) = child (map r ps) (turn r y)
event (selected j i) = selected j i
event (bound-result x) = bound-result (r x)

reply : Reply L X → Reply M Y
reply (y , log) = turn r y , map event log

state : State X → State Y
state (ys , os) = map r ys , map (turn r) os

private
  binds : ∀ ρ x → state (bind ρ x) ≡ bind (state ρ) (r x)
  binds (ys , os) x = cong (_, map (turn r) os) (spine-map r ys (x ∷ []))

  opens : ∀ ρ y → state (open-sum ρ y) ≡ open-sum (state ρ) (turn r y)
  opens ρ miss = refl
  opens ρ (hit x) = binds ρ x

  stores : ∀ m ρ y → state (keep m ρ y) ≡ keep m (state ρ) (turn r y)
  stores direct = opens
  stores optional (ys , os) y = cong (map r ys ,_) (spine-map (turn r) os (y ∷ []))

  lookup : ∀ os j → turn r (get miss os j) ≡ get miss (map (turn r) os) j
  lookup [] _ = refl
  lookup (_ ∷ _) zero = refl
  lookup (_ ∷ os) (suc j) = lookup os j

  rows : ∀ j p y l w → reply (select j p y l w) ≡ select j p (turn r y) (reply l) (reply w)
  rows j true miss l w = refl
  rows j true (hit _) l w = refl
  rows j false miss l w = refl
  rows j false (hit _) l w = refl

  reads : ∀ u v → S.Related u v → ∀ ρ t → r (A.read u ρ t) ≡ B.read v (state ρ) t
  reads (xs , f , _) (_ , g , _) (refl , p , _) (ys , _) t =
    S.Along.term {f} {g} p (S.together (S.selects xs) (S.selects ys)) t

  picks : ∀ u v → S.Related u v → ∀ ρ p y l w →
    r (A.matched u ρ p y l w) ≡ B.matched v (state ρ) p (turn r y) l w
  picks u v h ρ true miss l w = reads u v h ρ w
  picks u v h ρ false miss l w = reads u v h ρ l
  picks u v h ρ true (hit x) l w =
    trans (reads u v h (bind ρ x) l) (cong (λ σ → B.read v σ l) (binds ρ x))
  picks u v h ρ false (hit x) l w =
    trans (reads u v h (bind ρ x) w) (cong (λ σ → B.read v σ w) (binds ρ x))

  same-row : ∀ p y → choose-row p y ≡ choose-row p (turn r y)
  same-row true miss = refl
  same-row false miss = refl
  same-row true (hit _) = refl
  same-row false (hit _) = refl

  record-call : ∀ ps y t →
    reply (push (snd y ++ (child ps (fst y) ∷ [])) t) ≡
    push (snd (reply y) ++ (child (map r ps) (fst (reply y)) ∷ [])) (reply t)
  record-call ps (x , log) (z , later) = cong (turn r z ,_)
    (trans (spine-map event (log ++ (child ps x ∷ [])) later)
      (cong (_++ map event later) (spine-map event log (child ps x ∷ []))))

Together : Handlers L X b → Handlers M Y b → Set (ℓ ⊔ k)
Together {b = b} h g = ∀ {ts c} (i : Site ts c b) u v → S.Related u v →
  reply (h i u) ≡ g i v

natural : ∀ (b : Code T) (h : Handlers L X b) (g : Handlers M Y b) → Together {b = b} h g → ∀ u v → S.Related u v → ∀ ρ →
  reply (A.run b h u ρ) ≡ B.run b g v (state ρ)
natural (give t) h g ok u v q ρ = cong (λ z → hit z , []) (reads u v q ρ t)
natural (give-sum j) h g ok u v q ρ = cong (_, []) (lookup (snd ρ) j)
natural (bind-from j _ p l w b) h g ok u v q ρ =
  let y = get miss (snd ρ) j
      eq = lookup (snd ρ) j
      x = A.matched u ρ p y l w
      same = trans (picks u v q ρ p y l w) (cong (λ t → B.matched v (state ρ) p t l w) eq)
      chosen = trans (same-row p y) (cong (choose-row p) eq)
      tail = natural b (λ i → h (joined i)) (λ i → g (joined i)) (λ i → ok (joined i)) u v q (bind ρ x)
      right = B.run b (λ i → g (joined i)) v
      next-state = trans (binds ρ x) (cong (bind (state ρ)) same)
  in cong₂ push (cong₂ (λ i a → selected j i ∷ bound-result a ∷ []) chosen same)
       (trans tail (cong right next-state))
natural nothing h g ok u v q ρ = refl
natural (define t b) h g ok u v q ρ =
  let y = A.read u ρ t
      eq = reads u v q ρ t
  in trans (natural b (λ i → h (after i)) (λ i → g (after i)) (λ i → ok (after i)) u v q (bind ρ y))
    (cong (B.run b (λ i → g (after i)) v) (trans (binds ρ y) (cong (bind (state ρ)) eq)))
natural (request _ ts c b) h g ok u v q ρ =
  let a = shift d u c
      a′ = shift e v c
      move = S.shifted u v q c
      result = ok this a a′ move
      t = h this a
      ys = keep mode ρ (fst t)
      left = A.run b (λ i → h (next i)) u ys
      right = B.run b (λ i → g (next i)) v
      tail = natural b (λ i → h (next i)) (λ i → g (next i)) (λ i → ok (next i)) u v q ys
      next-state = trans (stores mode ρ (fst t)) (cong (λ z → keep mode (state ρ) (fst z)) result)
      pre = cong₂ (λ z ps → snd z ++ (child ps (fst z) ∷ [])) result (S.goal-law s a a′ move)
  in trans (record-call (A.target a) t left) (cong₂ push pre (trans tail (cong right next-state)))
natural (inspect-from j _ p l w) h g ok u v q ρ =
  let t = get miss (snd ρ) j
      σ = open-sum ρ t
      eq = lookup (snd ρ) j
      next-state = trans (opens ρ t) (cong (open-sum (state ρ)) eq)
      first′ = B.run l (λ i → g (first i)) v
      second′ = B.run w (λ i → g (second i)) v
      left = natural l (λ i → h (first i)) (λ i → g (first i)) (λ i → ok (first i)) u v q σ
      right = natural w (λ i → h (second i)) (λ i → g (second i)) (λ i → ok (second i)) u v q σ
  in trans (rows j p t (A.run l (λ i → h (first i)) u σ) (A.run w (λ i → h (second i)) u σ))
    (trans (cong₂ (select j p (turn r t)) left right)
      (cong₂ (λ y τ → select j p y (first′ τ) (second′ τ)) eq next-state))
