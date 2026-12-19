{-# OPTIONS --safe --without-K #-}

module Task.Release where

open import Foundation
open import Task.Tree using (Signature; Command; Reply)
open import Task.Structured using (Cleanup; done; step; _thenᶜ_)
import Task.Submission as Sub

-- Each sibling arrival has already claimed its own submission before
-- joining the queue. Its stored reply lives in the request's fibre.
record Buffered (S : Signature) : Set where
  constructor buffered
  field
    instance-id run-id : ℕ
  module L = Sub.Ledger S instance-id run-id
  field
    original : L.Ticket
    mode : Sub.Mode
    state : L.State
    reply : Reply S (L.request original)
    claimed : L.Held state original mode reply
  request = L.request original

consume : ∀ {S} (b : Buffered S) → Reply S (Buffered.request b)
consume = Buffered.reply

module Receipt (S : Signature) (i r : ℕ) where
  module L = Sub.Ledger S i r

  capture : ∀ {s t m} → L.Active s t m → Reply S (L.request t) → Buffered S
  capture {s} {t} {m} live v = buffered i r t m
    (L.update s t (L.buffered m (L.request t) v)) v (L.stored {s} {t} {m} live v)

  captured : ∀ {s t m} (live : L.Active s t m) (v : Reply S (L.request t)) →
             consume (capture {s} {t} {m} live v) ≡ v
  captured live v = refl

-- FIFO is about the order of admitted arrivals. Exclusion of repeated
-- claims and drains along a ledger trace is proved in Task.Submission.
module Drain (S : Signature) where
  Queue = List (Buffered S)

  data Event : Set where
    other : Buffered S → Event
    own : (q : Command S) → Reply S q → Event
    parked : Event

  -- The outstanding Step remains the head obligation until its own reply
  -- arrives. Even an outer cancellation cannot introduce a stop transition.
  data Run : Cleanup S → Queue → List Event → Queue → Set where
    finished : ∀ {xs} → Run done xs [] xs
    pause : ∀ {q k xs es ys} → Run (step q k) xs es ys →
            Run (step q k) xs (parked ∷ es) ys
    defer : ∀ {q k xs es ys} (b : Buffered S) →
            Run (step q k) (xs ++ (b ∷ [])) es ys →
            Run (step q k) xs (other b ∷ es) ys
    reply : ∀ {q k xs es ys} (r : Reply S q) → Run (k r) xs es ys →
            Run (step q k) xs (own q r ∷ es) ys

  no-early-exit : ∀ {q k xs ys} → ¬ Run (step q k) xs [] ys
  no-early-exit ()

  arrivals : List Event → Queue
  arrivals [] = []
  arrivals (parked ∷ es) = arrivals es
  arrivals (other b ∷ es) = b ∷ arrivals es
  arrivals (own q r ∷ es) = arrivals es

  fifo : ∀ {c xs es ys} → Run c xs es ys → ys ≡ xs ++ arrivals es
  fifo finished = sym (++-unit _)
  fifo (pause rest) = fifo rest
  fifo (defer {xs = xs} {es} b rest) = trans (fifo rest) (++-assoc xs (b ∷ []) (arrivals es))
  fifo (reply r rest) = fifo rest

  -- Forget scheduling events. No assumption of a time-independent host
  -- is needed: the same request can receive distinct replies at two steps.
  data Answers : Cleanup S → List (Σ (Command S) (Reply S)) → Set where
    end : Answers done []
    more : ∀ {q k rs} (r : Reply S q) → Answers (k r) rs →
           Answers (step q k) ((q , r) ∷ rs)

  local-replies : List Event → List (Σ (Command S) (Reply S))
  local-replies [] = []
  local-replies (parked ∷ es) = local-replies es
  local-replies (other b ∷ es) = local-replies es
  local-replies (own q r ∷ es) = (q , r) ∷ local-replies es

  complete : ∀ {c xs es ys} → Run c xs es ys → Answers c (local-replies es)
  complete finished = end
  complete (pause rest) = complete rest
  complete (defer b rest) = complete rest
  complete (reply r rest) = more r (complete rest)

  -- Every execution of two nested cleanups factors into an inner prefix
  -- and an outer suffix with exactly the intermediate pending queue.
  record Split (inner outer : Cleanup S) (xs : Queue) (es : List Event) (ys : Queue) : Set where
    constructor split
    field
      before after : List Event
      middle : Queue
      order : es ≡ before ++ after
      first : Run inner xs before middle
      second : Run outer middle after ys

  inside-out : (inner outer : Cleanup S) {xs : Queue} {es : List Event} {ys : Queue} →
               Run (inner thenᶜ outer) xs es ys → Split inner outer xs es ys
  inside-out done outer {xs} {es} run = split [] es xs refl finished run
  inside-out (step q k) outer (pause rest) with inside-out (step q k) outer rest
  ... | split us vs mid eq a b = split (parked ∷ us) vs mid (cong (parked ∷_) eq) (pause a) b
  inside-out (step q k) outer (defer x rest) with inside-out (step q k) outer rest
  ... | split us vs mid eq a b = split (other x ∷ us) vs mid (cong (other x ∷_) eq) (defer x a) b
  inside-out (step q k) outer (reply r rest) with inside-out (k r) outer rest
  ... | split us vs mid eq a b = split (own q r ∷ us) vs mid (cong (own q r ∷_) eq) (reply r a) b
