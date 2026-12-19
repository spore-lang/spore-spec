{-# OPTIONS --safe --without-K #-}

module Task.Machine where

open import Foundation
open import Task.Tree using (Signature; signature; _⊕_; ∅; Host)
open import Task.Structured using (Task; all-list; sequential)
open import Purity.Partial as P using (Machine; Step; tick; send; Diverges; module Termination)

-- Long-lived interactive state machine matching `task.Machine` in
-- spec/stdlib/task.sp: state transitions stay pure and terminating (`->`),
-- while the unbounded driver loop (`run_machine`) lives strictly in `~>`.
record StateMachine {i j k} (S : Set i) (Event : Set j) (Cmd : Set k) : Set (i ⊔ j ⊔ k) where
  constructor machine
  field
    initial : S
    update  : S → Event → S × List Cmd
open StateMachine public

private
  variable
    i j k : Level
    State : Set i
    Ev : Set j
    Cmd : Set k

step : StateMachine State Ev Cmd → State → Ev → State × List Cmd
step m = update m

simulate-from : StateMachine State Ev Cmd → State → List Ev → State
simulate-from m s [] = s
simulate-from m s (e ∷ es) = simulate-from m (fst (update m s e)) es

simulate : StateMachine State Ev Cmd → List Ev → State
simulate m = simulate-from m (initial m)

-- Finite simulation does not require any particular command protocol.
simulate-append : (m : StateMachine State Ev Cmd) (s : State) (xs ys : List Ev) →
                  simulate-from m s (xs ++ ys) ≡ simulate-from m (simulate-from m s xs) ys
simulate-append m s [] ys = refl
simulate-append m s (e ∷ es) ys = simulate-append m (fst (update m s e)) es ys

-- One step of the runtime loop: given a host to discharge the finite
-- command batch (`Task.all`), execute the pure transition and return the
-- next state without ever breaking termination of `update` or `Task.all`.
run-step : {S Event : Set} {Sig : Signature} →
           Host Sig → StateMachine S Event (Task Sig ⊤) → S → Event → S × List ⊤
run-step h m s e with update m s e
... | next-state , commands = next-state , sequential h (all-list commands)

run-step-state : {S Event : Set} {Sig : Signature}
                 (h : Host Sig) (m : StateMachine S Event (Task Sig ⊤)) (s : S) (e : Event) →
                 fst (run-step h m s e) ≡ fst (step m s e)
run-step-state h m s e = refl

-- Unbounded runtime driver loop in `Purity.Partial.Machine`.
-- Because the event loop never halts, `run_machine` belongs strictly to
-- `Runtime` (`~>`) and cannot be given a `Pure` termination certificate.
EventSource : Set → Signature
EventSource Event = signature ⊤ (λ _ → Event)

runtime-loop : {S Event : Set} {Sig : Signature} →
               Host Sig → StateMachine S Event (Task Sig ⊤) →
               Machine (EventSource Event) ⊥ S
runtime-loop h m s = send tt (λ e → fst (run-step h m s e))

-- Autonomous state machine driven by silent internal ticks proves why
-- unbounded loops have no termination certificate in Pure.
autonomous : {S : Set} {Sig : Signature} →
             Host Sig → StateMachine S ⊤ (Task Sig ⊤) → Machine ∅ ⊥ S
autonomous h m s = tick (fst (run-step h m s tt))

module NonTerminating where
  idle : StateMachine ⊤ ⊤ (Task ∅ ⊤)
  idle = machine tt (λ _ _ → tt , [])

  idle-host : Host ∅
  idle-host ()

  idle-loop : Machine ∅ ⊥ ⊤
  idle-loop = autonomous idle-host idle

  diverges : Diverges idle-loop tt
  diverges zero = refl
  diverges (suc n) = cong P.delay (diverges n)

  not-pure : ¬ Termination.Certificate idle-loop tt
  not-pure = Termination.self-edge idle-loop refl
