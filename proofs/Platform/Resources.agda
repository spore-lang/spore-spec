{-# OPTIONS --safe --without-K #-}

module Platform.Resources where

open import Foundation
open import Arithmetic.Natural using (_<_; ≤-refl; ≤-step; strict; suc-inj)

-- Names in the host model. These constructors describe the issuer's
-- representation, not public constructors in Spore.
record Address : Set where
  constructor address
  field
    instance-id table-id slot : ℕ
open Address public

record Handle : Set where
  constructor handle
  field
    location : Address
    generation : ℕ
open Handle public

data HandleResult (A : Set) : Set where
  ok : A → HandleResult A
  stale-handle : HandleResult A

private
  equal : (m n : ℕ) → Dec (m ≡ n)
  equal zero zero = yes refl
  equal zero (suc n) = no λ ()
  equal (suc m) zero = no λ ()
  equal (suc m) (suc n) with equal m n
  ... | yes p = yes (cong suc p)
  ... | no different = no (different ∘ suc-inj)

  same? : (h k : Handle) → Dec (h ≡ k)
  same? (handle (address i a j) g) (handle (address k b l) r)
    with equal i k | equal a b | equal j l | equal g r
  ... | no neq | _ | _ | _ = no (neq ∘ cong (instance-id ∘ location))
  ... | _ | no neq | _ | _ = no (neq ∘ cong (table-id ∘ location))
  ... | _ | _ | no neq | _ = no (neq ∘ cong (slot ∘ location))
  ... | _ | _ | _ | no neq = no (neq ∘ cong generation)
  ... | yes refl | yes refl | yes refl | yes refl = yes refl

record Lease : Set where
  constructor pin
  field
    resource : Handle
    operation : ℕ

-- Dropping a lease removes one outstanding operation, in any order.
data Remove (x : Lease) : List Lease → List Lease → Set where
  first : ∀ {xs} → Remove x (x ∷ xs) xs
  later : ∀ {y xs ys} → Remove x xs ys → Remove x (y ∷ xs) (y ∷ ys)

other-pins : ∀ {x y xs ys} → ¬ (x ≡ y) → Remove y xs ys → At x xs → At x ys
other-pins neq first here = abort (neq refl)
other-pins neq first (there p) = p
other-pins neq (later drop) here = here
other-pins neq (later drop) (there p) = there (other-pins neq drop p)

-- The provider serializes the following transitions for a single slot.
-- Unrelated slots cannot satisfy this slot's address comparison.
module Slot (a : Address) where
  data State : Set where
    vacant : ℕ → State
    live : ℕ → ℕ → List Lease → State
    closing : ℕ → List Lease → State

  data Event : Set where
    create begin-close dispose : Handle → Event
    acquire : Handle → Lease → Event
    relinquish : Lease → Event

  data Step : State → Event → State → Set where
    allocate : ∀ {g} → Step (vacant g) (create (handle a g)) (live g 0 [])
    admit : ∀ {g n ps} → Step (live g n ps)
              (acquire (handle a g) (pin (handle a g) n))
              (live g (suc n) (pin (handle a g) n ∷ ps))
    done : ∀ {g n ps ps′ l} → Remove l ps ps′ →
           Step (live g n ps) (relinquish l) (live g n ps′)
    revoke : ∀ {g n ps} → Step (live g n ps) (begin-close (handle a g)) (closing g ps)
    drain : ∀ {g ps ps′ l} → Remove l ps ps′ →
            Step (closing g ps) (relinquish l) (closing g ps′)
    release : ∀ {g} → Step (closing g []) (dispose (handle a g)) (vacant (suc g))

  -- There is no intermediate state between validation and pinning.
  Admission : State → Handle → Set
  Admission s h = Σ Lease λ l → Σ State λ s′ → Step s (acquire h l) s′

  decide : (s : State) (h : Handle) → Dec (Admission s h)
  decide (vacant _) _ = no λ { (_ , _ , ()) }
  decide (closing _ _) _ = no λ { (_ , _ , ()) }
  decide (live g n ps) h with same? h (handle a g)
  ... | yes refl = yes (_ , _ , admit)
  ... | no neq = no λ { (_ , _ , admit) → neq refl }

  use : State → Handle → HandleResult (Lease × State)
  use s h with decide s h
  ... | yes (l , s′ , _) = ok (l , s′)
  ... | no _ = stale-handle

  checked : ∀ {s h l s′} → use s h ≡ ok (l , s′) → Step s (acquire h l) s′
  checked {s} {h} eq with decide s h
  ... | no _ = abort (impossible eq)
    where
    impossible : ∀ {x : Lease × State} → stale-handle ≡ ok x → ⊥
    impossible ()
  ... | yes (_ , _ , action) with eq
  ...   | refl = action

  denied : ∀ {s h} → ¬ Admission s h → use s h ≡ stale-handle
  denied {s} {h} not-admitted with decide s h
  ... | no _ = refl
  ... | yes accepted = abort (not-admitted accepted)

  foreign : ∀ s h → ¬ (location h ≡ a) → use s h ≡ stale-handle
  foreign s h neq = denied {s} {h} λ { (_ , _ , admit) → neq refl }

  version : State → ℕ
  version (vacant g) = g
  version (live g _ _) = g
  version (closing g _) = g

  pins : State → List Lease
  pins (vacant _) = []
  pins (live _ _ ps) = ps
  pins (closing _ ps) = ps

  data Trace : State → List Event → State → Set where
    stay : ∀ {s} → Trace s [] s
    more : ∀ {s e r es t} → Step s e r → Trace r es t → Trace s (e ∷ es) t

  data Revoked (g : ℕ) : State → Set where
    stopping : ∀ {ps} → Revoked g (closing g ps)
    past : ∀ {s} → g < version s → Revoked g s

  increases : ∀ {s e t g} → g < version s → Step s e t → g < version t
  increases older allocate = older
  increases older admit = older
  increases older (done _) = older
  increases older revoke = older
  increases older (drain _) = older
  increases older release = ≤-step older

  newer : ∀ {g s es t} → g < version s → Trace s es t → g < version t
  newer p stay = p
  newer p (more step rest) = newer (increases p step) rest

  advance : ∀ {g s e t} → Revoked g s → Step s e t → Revoked g t
  advance stopping (drain _) = stopping
  advance stopping release = past (≤-refl _)
  advance (past older) step = past (increases older step)

  forever : ∀ {g s es t} → Revoked g s → Trace s es t → Revoked g t
  forever dead stay = dead
  forever dead (more step rest) = forever (advance dead step) rest

  -- No finite interleaving of returns, disposal, reuse and further
  -- operations can make a captured handle admissible again.
  expired : ∀ {h s} → Revoked (generation h) s → ¬ Admission s h
  expired stopping (_ , _ , ())
  expired (past older) (_ , _ , admit) = strict older

  stale-after-close : ∀ {g ps es s} → Trace (closing g ps) es s →
                      use s (handle a g) ≡ stale-handle
  stale-after-close {g} {s = s} trace =
    denied {s} {handle a g} (expired {handle a g} (forever stopping trace))

  no-second-close : ∀ {h ps es s t} → Trace (closing (generation h) ps) es s →
                    ¬ Step s (begin-close h) t
  no-second-close trace revoke with forever stopping trace
  ... | past older = strict older

  -- After the final return advances the generation, reusing the slot
  -- cannot authorize a second disposal of the same resource.
  no-second-dispose : ∀ {h s r es t u} → Step s (dispose h) r →
                      Trace r es t → ¬ Step t (dispose h) u
  no-second-dispose released trace release = strict (newer (disposed released) trace)
    where
    disposed : ∀ {s k t} → Step s (dispose k) t → generation k < version t
    disposed release = ≤-refl _

  -- An admitted operation keeps its pin across every transition except
  -- its own return. In particular, starting close cannot lose that pin.
  keeps : ∀ {s e t l} → Step s e t → At l (pins s) → ¬ (relinquish l ≡ e) → At l (pins t)
  keeps allocate () _
  keeps admit p _ = there p
  keeps (done drop) p neq = other-pins (neq ∘ cong relinquish) drop p
  keeps revoke p _ = p
  keeps (drain drop) p neq = other-pins (neq ∘ cong relinquish) drop p
  keeps release () _

  returned? : (l : Lease) (e : Event) → Dec (relinquish l ≡ e)
  returned? l (create _) = no λ ()
  returned? l (begin-close _) = no λ ()
  returned? l (dispose _) = no λ ()
  returned? l (acquire _ _) = no λ ()
  returned? (pin h i) (relinquish (pin k j)) with same? h k | equal i j
  ... | no neq | _ = no λ { refl → neq refl }
  ... | _ | no neq = no λ { refl → neq refl }
  ... | yes refl | yes refl = yes refl

  must-return : ∀ {s es t h u l} → At l (pins s) → Trace s es t → Step t (dispose h) u →
                At (relinquish l) es
  must-return () stay release
  must-return {l = l} p (more {e = e} step rest) end with returned? l e
  ... | yes refl = here
  ... | no neq = there (must-return (keeps step p neq) rest end)

  waits-for-every-use : ∀ {s h l t es u k v} → Step s (acquire h l) t →
                        Trace t es u → Step u (dispose k) v → At (relinquish l) es
  waits-for-every-use admit trace end = must-return here trace end

-- A closure can retain the old name. Slot 7 has moved from generation
-- 3 to generation 4 when that closure asks the host to read it again.
module Reuse where
  a = address 0 0 7
  open Slot a

  saved : ⊤ → Handle
  saved _ = handle a 3

  recycled : Trace (closing 3 [])
               (dispose (saved tt) ∷ create (handle a 4) ∷ []) (live 4 0 [])
  recycled = more release (more allocate stay)

  old-rejected : use (live 4 0 []) (saved tt) ≡ stale-handle
  old-rejected = stale-after-close recycled

  current-admitted : use (live 4 0 []) (handle a 4) ≡
    ok (pin (handle a 4) 0 , live 4 1 (pin (handle a 4) 0 ∷ []))
  current-admitted = refl
