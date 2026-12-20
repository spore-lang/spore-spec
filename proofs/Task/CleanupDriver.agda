{-# OPTIONS --safe --without-K #-}

module Task.CleanupDriver where

open import Foundation
open import Task.Tree using (Signature; signature; Reply)
open import Task.Structured using (Cleanup; done; step)
open import Task.Release using (Buffered)
import Task.Submission as Sub
import Task.Pending as Pending

-- One uninterruptible release, including a composition of nested cleanups.
-- A waiting cursor retains the issued ticket, not just the request: a
-- sibling can submit the same command and receive a different reply.
module Driver (S : Signature) (i r : ℕ) where
  module Q = Pending.Queue S i r
  open Q using (module L; module D; module R)

  data Cursor : Set where
    release : Cleanup S → Cursor
    waiting : (t : L.Ticket) → (Reply S (L.request t) → Cleanup S) → Cursor

  data Event : Set where
    sent : L.Ticket → Event
    received : (t : L.Ticket) → Reply S (L.request t) → Event
    saved : Buffered S → Event
    parked : Event

  -- The cleanup ticket is not looked up on resume. Its active status must
  -- follow from issuance and survive every intervening sibling arrival.
  data Run : Cursor → L.State → D.Queue → List Event → L.State → D.Queue → Set where
    finish : ∀ {s xs} → Run (release done) s xs [] s xs
    submit : ∀ {s xs q k es z ys} →
             Run (waiting (L.issue s q) k) (L.register s Sub.cleanup q) xs es z ys →
             Run (release (step q k)) s xs (sent (L.issue s q) ∷ es) z ys
    pause : ∀ {s xs t k es z ys} → Run (waiting t k) s xs es z ys →
            Run (waiting t k) s xs (parked ∷ es) z ys
    buffer : ∀ {s xs t k es z ys} u m → Sub.Cancellable m →
             (live : L.Active s u m) (v : Reply S (L.request u)) →
             let b = R.capture {s} {u} {m} live v in
             Run (waiting t k) (L.update s u (L.buffered m (L.request u) v)) (xs ++ (b ∷ [])) es z ys →
             Run (waiting t k) s xs (saved b ∷ es) z ys
    resume : ∀ {s xs t k es z ys} (v : Reply S (L.request t)) →
             Run (release (k v)) (L.update s t L.retired) xs es z ys →
             Run (waiting t k) s xs (received t v ∷ es) z ys

  no-resubmit : ∀ {t k s xs u es z ys} → ¬ Run (waiting t k) s xs (sent u ∷ es) z ys
  no-resubmit ()

  routed : ∀ {t k s xs u v es z ys} → Run (waiting t k) s xs (received u v ∷ es) z ys → t ≡ u
  routed (resume _ _) = refl

  private
    mode : ∀ {m n q p} → L.live m q ≡ L.live n p → m ≡ n
    mode refl = refl

    still-waiting : ∀ {s t u m} → L.Active s t Sub.cleanup → Sub.Cancellable m →
                    L.Active s u m → (v : Reply S (L.request u)) →
                    L.Active (L.update s u (L.buffered m (L.request u) v)) t Sub.cleanup
    still-waiting {s} {t} {u} {m} (o , e , lt , mine) can-stop (_ , _ , _ , other) v =
      o , e , lt , trans (Sub.untouched (L.at s) (L.index u) (L.buffered m (L.request u) v)
        (L.index t) apart) mine
      where
      apart : ¬ (L.index t ≡ L.index u)
      apart eq = Sub.uninterruptible (subst Sub.Cancellable
        (mode (trans (sym other) (trans (cong (L.at s) (sym eq)) mine))) can-stop)

    live-at : Cursor → L.State → Set
    live-at (release _) s = ⊤
    live-at (waiting t _) s = L.Active s t Sub.cleanup

    remaining : Cursor → Cleanup S
    remaining (release c) = c
    remaining (waiting t k) = step (L.request t) k

  project : List Event → List D.Event
  project [] = []
  project (sent _ ∷ es) = project es
  project (parked ∷ es) = D.parked ∷ project es
  project (saved b ∷ es) = D.other b ∷ project es
  project (received t v ∷ es) = D.own (L.request t) v ∷ project es

  -- The same execution supplies both premises of Pending.after-cleanup.
  sound : ∀ {p s xs es z ys} → Run p s xs es z ys → live-at p s →
          D.Run (remaining p) xs (project es) ys × Q.Admissions s (project es) z
  sound finish _ = D.finished , Q.stop
  sound (submit {s} {q = q} run) _ with sound run (L.registered s Sub.cleanup q)
  ... | drain , log = drain , Q.submit q log
  sound (pause run) live with sound run live
  ... | drain , log = D.pause drain , Q.pause log
  sound (buffer {s} {t = t} u m ok active v run) live
    with sound run (still-waiting {s} {t} {u} live ok active v)
  ... | drain , log = D.defer (R.capture {s} {u} {m} active v) drain , Q.save u m ok active v log
  sound (resume {t = t} v run) live with sound run tt
  ... | drain , log = D.reply v drain , Q.answer t live v log

  completed : ∀ {c s xs es z ys} → Run (release c) s xs es z ys → Q.Valid s xs →
              (ys ≡ xs ++ D.arrivals (project es)) × L.Steps s z × Q.Valid z ys
  completed run valid with sound run tt
  ... | drain , log = D.fifo drain , Q.after-cleanup drain log valid

  private
    retires : ∀ {t k s xs es z ys} → Run (waiting t k) s xs es z ys →
              L.Active s t Sub.cleanup → L.Locked L.delivered z t
    retires (pause run) live = retires run live
    retires (buffer {s} {t = t} u m ok active v run) live =
      retires run (still-waiting {s} {t} {u} live ok active v)
    retires (resume {s} {t = t} v run) (_ , _ , lt , _) =
      L.permanent {L.delivered} {L.update s t L.retired} {t = t}
        (lt , subst (L.Past L.delivered) (sym (Sub.written (L.at s) (L.index t) L.retired)) L.finished)
        (Q.admitted-steps (snd (sound run tt)))

  -- Every submission in the trace is retired, even if later steps submit
  -- an identical command. Neither another claim nor another drain is legal.
  retired : ∀ {p s xs es z ys t} → Run p s xs es z ys → At (sent t) es → L.Locked L.delivered z t
  retired finish ()
  retired (submit {s} {q = q} run) here = retires run (L.registered s Sub.cleanup q)
  retired (submit run) (there p) = retired run p
  retired (pause run) (there p) = retired run p
  retired (buffer _ _ _ _ _ run) (there p) = retired run p
  retired (resume _ run) (there p) = retired run p

  private
    parks : ℕ → List Event → List Event
    parks zero es = es
    parks (suc n) es = parked ∷ parks n es

    delay : ∀ {t k s xs es z ys} (n : ℕ) → Run (waiting t k) s xs es z ys →
            Run (waiting t k) s xs (parks n es) z ys
    delay zero run = run
    delay (suc n) run = pause (delay n run)

  -- Count arrivals, not submissions or wake-ups. A sibling can be the
  -- next arrival even though the cleanup is still waiting for its reply.
  schedule : (ℕ → ℕ) → List Event → List Event
  schedule lag [] = []
  schedule lag (sent t ∷ es) = sent t ∷ schedule lag es
  schedule lag (parked ∷ es) = schedule lag es
  schedule lag (received t v ∷ es) = parks (lag 0) (received t v ∷ schedule (lag ∘ suc) es)
  schedule lag (saved b ∷ es) = parks (lag 0) (saved b ∷ schedule (lag ∘ suc) es)

  reschedule : ∀ {p s xs es z ys} (lag : ℕ → ℕ) → Run p s xs es z ys →
               Run p s xs (schedule lag es) z ys
  reschedule lag finish = finish
  reschedule lag (submit run) = submit (reschedule lag run)
  reschedule lag (pause run) = reschedule lag run
  reschedule lag (buffer u m ok active v run) =
    delay (lag 0) (buffer u m ok active v (reschedule (lag ∘ suc) run))
  reschedule lag (resume v run) = delay (lag 0) (resume v (reschedule (lag ∘ suc) run))

  visible : List Event → List Event
  visible = schedule (λ _ → 0)

  private
    skip : ∀ n es → visible (parks n es) ≡ visible es
    skip zero es = refl
    skip (suc n) es = skip n es

  same-trace : ∀ lag es → visible (schedule lag es) ≡ visible es
  same-trace lag [] = refl
  same-trace lag (sent t ∷ es) = cong (sent t ∷_) (same-trace lag es)
  same-trace lag (parked ∷ es) = same-trace lag es
  same-trace lag (received t v ∷ es) = trans (skip (lag 0) (received t v ∷ schedule (lag ∘ suc) es))
    (cong (received t v ∷_) (same-trace (lag ∘ suc) es))
  same-trace lag (saved b ∷ es) = trans (skip (lag 0) (saved b ∷ schedule (lag ∘ suc) es))
    (cong (saved b ∷_) (same-trace (lag ∘ suc) es))

-- The acquisition and both releases request 7. Only the first release's
-- reply determines the next command; the acquisition's 17 stays queued.
module SameCommand where
  S = signature ℕ (λ _ → ℕ)
  open Driver S 0 0
  open Q using (module L; module R)

  sibling = L.issue L.empty 7
  start = L.register L.empty Sub.acquisition 7
  first = L.issue start 7
  active = L.register start Sub.cleanup 7
  live : L.Active active sibling Sub.acquisition
  live = L.keeps-active {start} {sibling} (L.registered L.empty Sub.acquisition 7) Sub.cleanup 7
  receipt = R.capture {active} {sibling} {Sub.acquisition} live 17
  held = L.update active sibling (L.buffered Sub.acquisition 7 17)
  next = L.update held first L.retired
  second = L.issue next 7
  final = L.update (L.register next Sub.cleanup 7) second L.retired

  cleanup : Cleanup S
  cleanup = step 7 λ x → step (suc x) λ _ → done
  trace = sent first ∷ saved receipt ∷ received first 6 ∷ sent second ∷ received second 8 ∷ []
  example : Run (release cleanup) start [] trace final (receipt ∷ [])
  example = submit (buffer sibling Sub.acquisition Sub.stop-acquire live 17
    (resume 6 (submit (resume 8 finish))))
