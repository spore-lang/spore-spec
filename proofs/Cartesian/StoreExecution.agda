{-# OPTIONS --safe --without-K #-}

-- A direct interpreter on actual closures and a comparison with the
-- position-based machine at every observation depth.
module Cartesian.StoreExecution where

open import Foundation hiding (here)
open import PathRules using (Rules; module Derived)
open import Task.Tree using (∅)
import Purity.Partial as Runtime
open import Cartesian.Execution using (Step; halt; tick; module Run)
open import Cartesian.Store
open import Cartesian.Uniform using (Line; El)

module Semantics (R : Rules) (L : Layout) (body : Machine.Body R L) where
  open Layout L
  open Machine R L
  open Derived R using (funext)

  module Direct {i} (A : Set i) where
    State : Set i
    State = Σ ℕ λ n → Bool × Closure (Slot n) A × Heap n A

    -- Read code and captures from the active closure. Calls always
    -- fetch the target from the current store, even after overwriting it.
    module Enter (n : ℕ) (b : Bool) (k : Closure (Slot n) A) (h : Heap n A) where
      label = fst (fst k)
      ptr = snd (fst k)
      env = snd k

      value : Source label → Closure (Slot n) A
      value (close v) = rename ptr env v
      value (fetch x) = h (ptr x)

      perform : Instruction label → Runtime.Step ∅ State State
      perform finish = Runtime.halt (n , b , k , h)
      perform (call x a) = Runtime.tick (n , a , h (ptr x) , h)
      perform (write x v next) = Runtime.tick
        (n , b , rename ptr env next , Update.put {n = n} h (ptr x) (value v))
      perform (allocate v next) = Runtime.tick
        (suc n , b , rename (extend ptr) env next , grow h (value v))

    step : Runtime.Machine ∅ State State
    step (n , b , k , h) = Enter.perform n b k h (body (fst (fst k)) b)

    -- Materialize each closure by looking up its captured values.
    decode : ∀ s → (Place s → A) → State
    decode (n , b , regs) k = n , b , entry here , λ r → entry (inr r)
      where
        entry : Register n → Closure (Slot n) A
        entry r = regs r , λ j → k (r , j)

    realize : ∀ s → (Place s → A) → Step memory s → Runtime.Step ∅ State State
    realize s k halt = Runtime.halt (decode s k)
    realize s k (tick t route) = Runtime.tick (decode t (k ∘ route))

    module Check (n : ℕ) (b : Bool) (regs : Register n → Entry (Slot n))
                 (k : Place (n , b , regs) → A) where
      open AtState n b regs
      active = rename id k (load here)
      heap : Heap n A
      heap r = rename id k (store r)
      module E = Enter n b active heap

      source-law : ∀ v → E.value v ≡ rename id k (source v)
      source-law (close _) = refl
      source-law (fetch _) = refl

      put-law : ∀ x v r → Update.put {n = n} heap (ptr x) (E.value v) r ≡
                rename id k (Update.put {n = n} store (ptr x) (source v) r)
      put-law x v r with equal n (ptr x) r
      ... | yes _ = source-law v
      ... | no _ = refl

      grow-law : ∀ v r → grow heap (E.value v) r ≡ rename id k (grow store (source v) r)
      grow-law v (inl _) = cong weaken (source-law v)
      grow-law v (inr _) = refl

      correct : ∀ op → E.perform op ≡ realize shape k (execute op)
      correct finish = refl
      correct (call x a) = refl
      correct (write x v next) =
        cong (λ h → Runtime.tick (n , b , rename ptr (snd active) next , h)) (funext (put-law x v))
      correct (allocate v next) =
        cong (λ h → Runtime.tick (suc n , b , rename (extend ptr) (snd active) next , h)) (funext (grow-law v))

    step-law : ∀ s k → step (decode s k) ≡ realize s k (program body s)
    step-law (n , b , regs) k = Check.correct n b regs k (body (fst (regs here)) b)

  module AtPoint {X i} (A : Line X i) w t where
    module C = Run R memory (program body) A
    open C.Tree using (done; delay; request)
    open Direct (El A w t)

    readback : ∀ n → El (C.view n) w t → Runtime.Observation ∅ State
    readback zero _ = Runtime.cut
    readback (suc _) (done , v) = Runtime.result (decode (fst (v tt)) (snd (v tt)))
    readback (suc n) (delay , k) = Runtime.delay (readback n (k tt))
    readback (suc _) (request () , _)

    agrees : ∀ n s k →
             Runtime.observe (Runtime.silent-probe n) step (decode s k) ≡ readback n (C.eval n s k)
    agrees zero s k = refl
    agrees (suc n) s k with program body s | step-law s k
    ... | halt | e rewrite e = refl
    ... | tick d route | e rewrite e = cong Runtime.delay (agrees n d (k ∘ route))
