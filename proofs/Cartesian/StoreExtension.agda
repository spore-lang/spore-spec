{-# OPTIONS --safe --without-K #-}

-- A client may already have allocated more cells when a closure runs.
-- The old region need not even be a contiguous suffix of the new heap.
module Cartesian.StoreExtension where

open import Foundation
open import PathRules using (Rules; module Derived)
open import Cartesian.Store
open import Cartesian.Uniform using (Line; El; Tube; Kan; Preserves; fill)
open import Cartesian.Execution using (module Run)
open import Cartesian.StoreExecution using (module Semantics)
import Purity.Partial as P

record Embedding (n m : ℕ) : Set where
  constructor embed
  field
    send : Slot n → Slot m
    injective : ∀ {x y} → send x ≡ send y → x ≡ y
open Embedding public

private
  variable
    n m : ℕ

-- Both executions allocate a fresh cell. Old addresses now start
-- one place further along in both heaps, regardless of their sizes.
lift : Embedding n m → Embedding (suc n) (suc m)
send (lift e) = extend (send e)
injective (lift e) {inl _} {inl _} _ = refl
injective (lift {m = m} e) {inr x} {inr y} p = cong inr (injective e (strip p))
  where
    strip : ∀ {a b : Slot m} → inr {A = ⊤} a ≡ inr b → a ≡ b
    strip refl = refl

-- Comparison can simultaneously change the payload representation.
-- No injectivity, inverse or set property is needed for the payload.
module Future (R : Rules) (L : Layout) (body : Machine.Body R L)
              {i j} {A : Set i} {B : Set j} (convert : A → B) where
  open Machine R L
  module Model = Semantics R L body
  module Left = Model.Direct A
  module Right = Model.Direct B

  transfer : Embedding n m → Closure (Slot n) A → Closure (Slot m) B
  transfer e = rename (send e) convert

  Agrees : Embedding n m → Heap n A → Heap m B → Set j
  Agrees e h k = ∀ r → k (send e r) ≡ transfer e (h r)

  -- Only the image of e is constrained. The other cells can contain
  -- arbitrary closures, including closures pointing back into the image.
  data Related : Left.State → Right.State → Set (i ⊔ j) where
    related : ∀ {n m b x y h k} (e : Embedding n m) →
              y ≡ transfer e x → Agrees e h k →
              Related (n , b , x , h) (m , b , y , k)

  module Pair {n m} (e : Embedding n m) (h : Heap n A) (k : Heap m B)
              (same : Agrees e h k) where
    write-law : ∀ r {x y} → y ≡ transfer e x →
                Agrees e (Update.put {n = n} h r x) (Update.put {n = m} k (send e r) y)
    write-law r eq s with equal n r s | equal m (send e r) (send e s)
    ... | yes _ | yes _ = eq
    ... | no _ | no _ = same s
    ... | yes p | no q = abort (q (cong (send e) p))
    ... | no p | yes q = abort (p (injective e q))

    allocate-law : ∀ {x y} → y ≡ transfer e x → Agrees (lift e) (grow h x) (grow k y)
    allocate-law eq (inl _) = cong weaken eq
    allocate-law eq (inr r) = cong weaken (same r)

    module Active (b : Bool) (f : Closure (Slot n) A) where
      module U = Left.Enter n b f h
      module V = Right.Enter m b (transfer e f) k

      value : ∀ v → V.value v ≡ transfer e (U.value v)
      value (close v) = refl
      value (fetch x) = same (U.ptr x)

      binder : extend V.ptr ≡ send (lift e) ∘ extend U.ptr
      binder = Derived.funext R λ { (inl _) → refl ; (inr _) → refl }

      sim : ∀ op → P.Match Related Related (U.perform op) (V.perform op)
      sim finish = P.end (related e refl same)
      sim (call r a) = P.silent (related e (same (U.ptr r)) same)
      sim (write r v next) = P.silent (related e refl (write-law (U.ptr r) (value v)))
      sim (allocate v next) = P.silent (related (lift e)
        (cong (λ f → rename f V.env next) binder) (allocate-law (value v)))

  simulation : ∀ {x y} → Related x y → P.Match Related Related (Left.step x) (Right.step y)
  simulation (related {b = b} {x = f} {h = h} {k = k} e refl same) =
    Pair.Active.sim e h k same b f (body (fst (fst f)) b)

  open P.Simulation Left.step Right.step Related Related simulation public using (compatible)

  divergence : ∀ {x y} → Related x y →
               (P.Diverges Left.step x → P.Diverges Right.step y) ×
               (P.Diverges Right.step y → P.Diverges Left.step x)
  divergence r = P.divergence Related (λ p → compatible p r)

  -- A common instance needs no simulation evidence from the caller.
  -- Weaken all old captures, convert all old values, then add one cell.
  older : ∀ n → Embedding n (suc n)
  send (older n) = inr
  injective (older n) refl = refl

  add : (x : Left.State) → Closure (Slot (fst x)) B → Right.State
  add (n , b , k , h) v =
    suc n , b , transfer (older n) k , grow (λ r → rename id convert (h r)) v

  added : ∀ x v → Related x (add x v)
  added (n , b , k , h) v = related (older n) refl (λ _ → refl)

-- End-to-end: compare filling the already executed boundary with
-- interpreting the filled input in a larger, independently chosen heap.
module Filling (R : Rules) (L : Layout) (body : Machine.Body R L)
               {X i} (A : Line X i) where
  module C = Run R (Machine.memory R L) (Machine.program R L body) A
  module S = Semantics R L body

  module AtTarget (K : Kan A) (stable : Preserves C.Value.forget K K)
                  {r φ} (b : Tube C.states r φ) w t where
    module F = C.Fill K stable
    module Here = S.AtPoint A w t
    module D = S.Direct (El A w t)

    input = fill (F.state-kan b) w t
    before = D.decode (fst input) (snd input)
    output = fill (F.run-kan (F.boundary b)) w t
    result = λ n → Here.readback n (C.T.Cone.observe output n)

    commutes : ∀ n → P.observe (P.silent-probe n) D.step before ≡ result n
    commutes n = trans (Here.agrees n (fst input) (snd input))
      (cong (λ c → Here.readback n (C.T.Cone.observe c n)) (F.commute b w t))

    module Larger {j} {B : Set j} (convert : El A w t → B) where
      open Future R L body convert

      compare : ∀ n {z} → Related before z →
                P.Agrees Related (result n) (P.observe (P.silent-probe n) Right.step z)
      compare n {z} witness =
        subst (λ a → P.Agrees Related a (P.observe (P.silent-probe n) Right.step z))
              (commutes n) (compatible (P.silent-probe n) witness)

      allocate : ∀ n v →
        P.Agrees Related (result n) (P.observe (P.silent-probe n) Right.step (add before v))
      allocate n v = compare n (added before v)
