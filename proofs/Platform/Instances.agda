{-# OPTIONS --safe --without-K #-}

module Platform.Instances where

open import Foundation
open import Platform.Contract
open import Task.Tree using (Tree; done; run; request)
open import Task.Resumption using (Handler; module Execution)
open import Agda.Builtin.String using (String)

-- The state threaded by a handler is local to one instance. It includes
-- any event queue and authorizations. Intentional sharing of an external
-- device by two handlers is outside this disjoint-state hypothesis.
module Program {spec host : Interface} (linkage : Link spec host)
               {App : Set} (adapter : Adapter spec App) (app : App) where

  Input = Call (exports host)
  Device = protocol (operations spec)

  -- A pure export cannot call the runtime. Embed its value as a finished
  -- tree so both kinds of callbacks use the same execution interface.
  lift-call : ∀ {A : Set} (mode : Bool) → Tree (effects spec mode) A → Tree Device A
  lift-call true tree = tree
  lift-call false tree = done (run tree)

  code : (c : Input) → Tree Device (Response c)
  code c = lift-call (runtime (operation c)) (invoke linkage (connect adapter app) c)

  module Bound {State : Set} (provider : Handler (protocol (operations host)) State) where
    dispatch = bind-host linkage provider

    module Run (c : Input) = Execution Device State (Response c) dispatch

    execute : (c : Input) → State → Run.Outcome c
    execute c = Run.blocking c (code c)

    -- The state and the typed result of the host-selected export are
    -- the same at every choice of finite suspension points.
    resumable : (c : Input) (s : State) (latency : Run.Key c → ℕ) (i : Run.Key c) →
                Run.Finishes c (Run.active {c} i (code c) s) (execute c s)
    resumable c s latency i = Run.complete c latency i (code c) s

    consume : Input → State → State
    consume c s = Run.final {c} (execute c s)

  -- Two calls into the same image may be waiting at the same time.
  -- Events are routed to the intended instance. Each Step checks that
  -- invocation's current key. Providers and state types can differ.
  module Concurrent {S T : Set}
                    (first : Handler (protocol (operations host)) S)
                    (second : Handler (protocol (operations host)) T)
                    (x y : Input) where
    module P = Bound first
    module Q = Bound second
    module L = P.Run x
    module R = Q.Run y

    data Together : L.Cursor → R.Cursor → L.Outcome → R.Outcome → Set where
      returned : ∀ {i j a b s t} →
                 Together (L.active i (done a) s) (R.active j (done b) t)
                          (L.outcome [] a s) (R.outcome [] b t)
      on-left : ∀ {u u′ v a p q} (e : L.Step u a u′) → Together u′ v p q →
                Together u v (L.record-step e p) q
      on-right : ∀ {u v v′ b p q} (e : R.Step v b v′) → Together u v′ p q →
                 Together u v p (R.record-step e q)

    -- Project away exactly the other instance's steps. This retains
    -- the trace, typed return and final device state on each side.
    project : ∀ {u v p q} → Together u v p q → L.Finishes u p × R.Finishes v q
    project returned = L.finish , R.finish
    project (on-left e rest) with project rest
    ... | l , r = L.advance e l , r
    project (on-right e rest) with project rest
    ... | l , r = l , R.advance e r

    independent : ∀ {i j s t p q} →
                  Together (L.active i (code x) s) (R.active j (code y) t) p q →
                  (P.execute x s ≡ p) × (Q.execute y t ≡ q)
    independent run with project run
    ... | l , r = L.sound l , R.sound r

    -- A concrete scheduling witness. While both sides have work, give
    -- each one step, including any pauses. Then drain the remaining side.
    alternate : ∀ {u v p q} → L.Finishes u p → R.Finishes v q → Together u v p q
    alternate L.finish R.finish = returned
    alternate L.finish (R.advance e r) = on-right e (alternate L.finish r)
    alternate (L.advance e l) R.finish = on-left e (alternate l R.finish)
    alternate (L.advance e l) (R.advance f r) = on-left e (on-right f (alternate l r))

    interleave : (s : S) (t : T) (i : L.Key) (j : R.Key) →
              (L.Key → ℕ) → (R.Key → ℕ) →
              Together (L.active i (code x) s) (R.active j (code y) t)
                       (P.execute x s) (Q.execute y t)
    interleave s t i j left-delay right-delay =
      alternate (P.resumable x s left-delay i) (Q.resumable y t right-delay j)

-- Projection of *any* interleaving of two local state machines. State
-- can include the continuation of a pending call as well as its device.
module Interleaving {A B X Y : Set} (left : X → A → A) (right : Y → B → B) where
  Event = X ⊎ Y

  play : List Event → A × B → A × B
  play [] stores = stores
  play (inl x ∷ rest) (a , b) = play rest (left x a , b)
  play (inr y ∷ rest) (a , b) = play rest (a , right y b)

  project-left : List Event → List X
  project-left [] = []
  project-left (inl x ∷ rest) = x ∷ project-left rest
  project-left (inr _ ∷ rest) = project-left rest

  project-right : List Event → List Y
  project-right [] = []
  project-right (inl _ ∷ rest) = project-right rest
  project-right (inr y ∷ rest) = y ∷ project-right rest

  alone : ∀ {C Z : Set} → (Z → C → C) → List Z → C → C
  alone update [] c = c
  alone update (z ∷ rest) c = alone update rest (update z c)

  isolated : (events : List Event) (a : A) (b : B) →
             play events (a , b) ≡ (alone left (project-left events) a ,
                                     alone right (project-right events) b)
  isolated [] a b = refl
  isolated (inl x ∷ rest) a b = isolated rest (left x a) b
  isolated (inr y ∷ rest) a b = isolated rest a (right y b)

-- One application, one private write slot and two separate buffers.
-- The application only sees the platform's public print function.
module Console where
  write = port 1 (string ∷ []) (plain unit) true
  send = port 2 (string ∷ []) (plain unit) true
  contract = interface (origin 3 4 5) (write ∷ []) (send ∷ [])

  singleton : ∀ p → Exact (p ∷ []) (p ∷ [])
  singleton p = exact (fresh (λ ()) empty) (fresh (λ ()) empty) id id

  checked : Link contract contract
  checked = link refl (singleton write) (singleton send)
    (λ { here → refl ; (there ()) })
    (λ { here (there ()) ; (there ()) })

  output : Handler (protocol (operations contract)) (List String)
  output (call .write here (text , tt)) buffer = tt , buffer ++ (text ∷ [])
  output (call _ (there ()) _) _

  App = String → Tree (protocol (operations contract)) ⊤

  print : App
  print text = request (protocol (operations contract)) (call write here (text , tt))

  bridge : Adapter contract App
  bridge app = done λ where
    (call .send here (text , tt)) → app text
    (call _ (there ()) _)

  module Image = Program checked bridge print
  module VM = Image.Bound output
  module Both = Interleaving VM.consume VM.consume

  message : String → Image.Input
  message text = call send here (text , tt)

  schedule = inl (message "1") ∷ inr (message "2") ∷ inl (message "3") ∷ []

  split-output : Both.play schedule ([] , []) ≡ (("1" ∷ "3" ∷ []) , ("2" ∷ []))
  split-output = Both.isolated schedule [] []

  -- In the event host both exports suspend before the first reply is
  -- consumed. After any interleaving of those calls, A sends again.
  module Pair = Image.Concurrent output output (message "1") (message "2")

  suspended-output : ∀ {i j p q} →
    Pair.Together (Pair.L.active i (Image.code (message "1")) [])
                  (Pair.R.active j (Image.code (message "2")) []) p q →
    (VM.consume (message "3") (Pair.L.final p) , Pair.R.final q) ≡ Both.play schedule ([] , [])
  suspended-output run with Pair.independent run
  ... | refl , refl = refl

  -- Giving the callback a different implementation of the right type
  -- cannot by itself guarantee that this implementation writes anything.
  ignore : Handler (protocol (operations contract)) (List String)
  ignore (call .write here _) buffer = tt , buffer
  ignore (call _ (there ()) _) _

  module Silent = Image.Bound ignore

  signature-insufficient : ¬ (Silent.consume (message "1") [] ≡ ("1" ∷ []))
  signature-insufficient ()
