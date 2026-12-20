{-# OPTIONS --safe --without-K #-}

module Task.Pending where

open import Foundation
open import Arithmetic.Natural using (_<_; ≤-step; strict)
open import Task.Tree using (Signature; Reply)
open import Task.Release using (Buffered; buffered; module Receipt; module Drain)
import Task.Submission as Sub

-- A receipt certifies its own snapshot. To use several receipts together
-- they must still be held in one ledger, at distinct serials of this run.
module Queue (S : Signature) (i r : ℕ) where
  module L = Sub.Ledger S i r
  module D = Drain S
  module R = Receipt S i r

  serial : Buffered S → ℕ
  serial (buffered j k t _ _ _ _) = Sub.Ledger.index S j k t

  data Apart (n : ℕ) : D.Queue → Set where
    end : Apart n []
    skip : ∀ {b xs} → ¬ (serial b ≡ n) → Apart n xs → Apart n (b ∷ xs)

  data Valid (s : L.State) : D.Queue → Set where
    empty : Valid s []
    keep : ∀ {t m old v xs} {h : L.Held old t m v} → L.Held s t m v →
           Apart (L.index t) xs → Valid s xs → Valid s (buffered i r t m old v h ∷ xs)

  private
    separate : ∀ {s t m v u n} → L.Held s t m v → L.Active s u n → ¬ (L.index t ≡ L.index u)
    separate {s} (_ , _ , _ , held) (_ , _ , _ , live) eq
      with trans (sym held) (trans (cong (L.at s) eq) live)
    ... | ()

    extend : ∀ {n b xs} → Apart n xs → ¬ (serial b ≡ n) → Apart n (xs ++ (b ∷ []))
    extend end neq = skip neq end
    extend (skip p rest) neq = skip p (extend rest neq)

    different : ∀ {s t m v u x} → L.Held s t m v → ¬ (L.index t ≡ L.index u) →
                L.Held (L.update s u x) t m v
    different {s} {t} {u = u} {x} (o , e , lt , held) neq =
      o , e , lt , trans (Sub.untouched (L.at s) (L.index u) x (L.index t) neq) held

  enqueue : ∀ {s xs t m} (live : L.Active s t m) (v : Reply S (L.request t)) → Valid s xs →
            Valid (L.update s t (L.buffered m (L.request t) v)) (xs ++ (R.capture {s} {t} {m} live v ∷ []))
  enqueue {s} {t = t} {m} live v empty = keep (L.stored {s} {t} {m} live v) end empty
  enqueue {s} {t = t} {m} live v (keep {u} held apart rest) =
    keep (different {s} {u} {u = t} held neq) (extend apart (neq ∘ sym))
         (enqueue {s} {t = t} {m} live v rest)
    where
    neq = separate {s} {u} {u = t} held live

  private
    omit : ∀ {n b ys} (xs : D.Queue) → Apart n (xs ++ (b ∷ ys)) →
           (¬ (serial b ≡ n)) × Apart n (xs ++ ys)
    omit [] (skip p rest) = p , rest
    omit (_ ∷ xs) (skip p rest) with omit xs rest
    ... | neq , tail = neq , skip p tail

    retire : ∀ {s t xs} → Apart (L.index t) xs → Valid s xs → Valid (L.update s t L.retired) xs
    retire end empty = empty
    retire {s} {t} (skip neq more) (keep {u} held apart rest) =
      keep (different {s} {u} {u = t} held neq) apart (retire {s} {t} more rest)

  -- An empty prefix is FIFO delivery. Cancellation can instead consume a
  -- receipt in the middle, without cancelling it again or reordering peers.
  data Taken (s : L.State) (rest : D.Queue) : Buffered S → Set where
    taken : ∀ {t m old v} {h : L.Held old t m v} → L.Held s t m v →
            Valid (L.update s t L.retired) rest → Taken s rest (buffered i r t m old v h)

  extract : ∀ {s b ys} (xs : D.Queue) → Valid s (xs ++ (b ∷ ys)) → Taken s (xs ++ ys) b
  extract {s} [] (keep {t} held apart rest) = taken held (retire {s} {t} apart rest)
  extract {s} (_ ∷ xs) (keep {u} held apart rest) with omit xs apart | extract xs rest
  ... | neq , distinct | taken {t} ready tail =
    taken ready (keep (different {s} {u} {u = t} held (neq ∘ sym)) distinct tail)

  -- Drain.Run records arrivals, not submissions. Match every event against
  -- the evolving ledger, allowing new cleanup tickets between arrivals.
  data Admissions (s : L.State) : List D.Event → L.State → Set where
    stop : Admissions s [] s
    pause : ∀ {es z} → Admissions s es z → Admissions s (D.parked ∷ es) z
    submit : ∀ {es z} q → Admissions (L.register s Sub.cleanup q) es z → Admissions s es z
    answer : ∀ {es z} t → L.Active s t Sub.cleanup → (v : Reply S (L.request t)) →
             Admissions (L.update s t L.retired) es z → Admissions s (D.own (L.request t) v ∷ es) z
    save : ∀ {es z} t m → Sub.Cancellable m → (live : L.Active s t m) (v : Reply S (L.request t)) →
           Admissions (L.update s t (L.buffered m (L.request t) v)) es z →
           Admissions s (D.other (R.capture {s} {t} {m} live v) ∷ es) z

  private
    register : ∀ {s xs} m q → Valid s xs → Valid (L.register s m q) xs
    register m q empty = empty
    register {s} m q (keep {t} (o , e , lt , p) apart rest) =
      keep (o , e , ≤-step lt , trans (Sub.untouched (L.at s) (L.fresh s) (L.live m q)
        (L.index t) (λ eq → strict (subst (_< L.fresh s) eq lt))) p) apart (register m q rest)

    outside : ∀ {s t m xs} → L.Active s t m → Valid s xs → Apart (L.index t) xs
    outside live empty = end
    outside {s} {t} {m} live (keep {u} held _ rest) =
      skip (separate {s} {u} {u = t} held live) (outside {s} {t} {m} live rest)

    append : ∀ {s z xs es} → Admissions s es z → Valid s xs → L.Steps s z × Valid z (xs ++ D.arrivals es)
    append {s} {xs = xs} stop valid = L.stay , subst (Valid s) (sym (++-unit xs)) valid
    append (pause log) valid = append log valid
    append (submit q log) valid with append log (register Sub.cleanup q valid)
    ... | steps , result = L.more (L.submit Sub.cleanup q) steps , result
    append {s} (answer t live v log) valid
      with append log (retire {s} {t} (outside {s} {t} {Sub.cleanup} live valid) valid)
    ... | steps , result = L.more (L.take t Sub.cleanup live (L.complete v)) steps , result
    append {s} {z} {xs} (save {es} t m _ live v log) valid
      with append log (enqueue {s} {t = t} {m} live v valid)
    ... | steps , result = L.more (L.take t m live (L.hold v)) steps ,
      subst (Valid z) (++-assoc xs (R.capture {s} {t} {m} live v ∷ []) (D.arrivals es)) result

  admitted-steps : ∀ {s es z} → Admissions s es z → L.Steps s z
  admitted-steps log = fst (append log empty)

  after-cleanup : ∀ {c xs es ys s z} → D.Run c xs es ys → Admissions s es z →
                  Valid s xs → L.Steps s z × Valid z ys
  after-cleanup {z = z} run log valid with append log valid
  ... | steps , result = steps , subst (Valid z) (sym (D.fifo run)) result

  -- A finite queue can be drained completely. The stronger ledger boundary
  -- excludes both claiming and delivering any of these serials again.
  clear : ∀ {s} (xs : D.Queue) → Valid s xs → Σ L.State λ z → L.Steps s z ×
          (∀ {b} → At b xs → (serial b < L.fresh z) × L.Past L.delivered (L.at z (serial b)))
  clear [] empty = _ , L.stay , λ ()
  clear {s} (_ ∷ xs) (keep {t} {m} {v = v} held@(_ , _ , lt , _) apart rest)
    with clear xs (retire {s} {t} apart rest)
  ... | z , steps , past = z , L.more (L.drain t m v held) steps , λ where
    here → L.permanent {L.delivered} {L.update s t L.retired} {t = t}
      (lt , subst (L.Past L.delivered)
        (sym (Sub.written (L.at s) (L.index t) L.retired)) L.finished) steps
    (there p) → past p
