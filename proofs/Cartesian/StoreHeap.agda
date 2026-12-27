{-# OPTIONS --safe --without-K #-}

-- Identify the closure heap with a homogeneous instance of the existing
-- heterogeneous reference store. Every position corresponds to an
-- actual typed address, and updating it produces the same entire heap.
module Cartesian.StoreHeap where

open import Foundation
open import PathRules using (Rules; module Derived)
open import Cartesian.Store
import Purity.Reference as Ref

module Representation (R : Rules) {i} (V : Set i) where
  record Tag : Set i where
    constructor item

  module Raw = Ref.Store Tag (λ _ → V)
  open Raw using (Heap; empty; new; Ref; newest; older; get; set)

  world : ℕ → List Tag
  world zero = []
  world (suc n) = item ∷ world n

  pointer : ∀ n → Slot n → Ref (world n) item
  pointer (suc n) (inl _) = newest
  pointer (suc n) (inr r) = older (pointer n r)

  image : ∀ n → (Slot n → V) → Heap (world n)
  image zero _ = empty
  image (suc n) h = new (h (inl tt)) (image n (h ∘ inr))

  read : ∀ n h r → get (pointer n r) (image n h) ≡ h r
  read (suc n) h (inl _) = refl
  read (suc n) h (inr r) = read n (h ∘ inr) r

  write : ∀ n h r v → image n (Update.put {n = n} h r v) ≡ set (pointer n r) v (image n h)
  write (suc n) h (inl _) v = refl
  write (suc n) h (inr r) v =
    cong (new (h (inl tt))) (trans (cong (image n) (Derived.funext R tail)) (write n (h ∘ inr) r v))
    where
      tail : ∀ s → Update.put {n = suc n} h (inr r) v (inr s) ≡
                  Update.put {n = n} (h ∘ inr) r v s
      tail s with equal n r s
      ... | yes _ = refl
      ... | no _ = refl

module Closures (R : Rules) (L : Layout) {i} (A : Set i) where
  open Machine R L using (Closure; Heap; weaken; grow)
  module AtSize (n : ℕ) = Representation R (Closure (Slot n) A)

  -- The representation at n + 1 uses precisely the old heap with
  -- every captured address weakened, followed by the fresh allocation.
  allocate : ∀ n (h : Heap n A) v →
             AtSize.image (suc n) (suc n) (grow h v) ≡
             AtSize.Raw.new (weaken v) (AtSize.image (suc n) n (weaken ∘ h))
  allocate n h v = refl

  old-address : ∀ n (h : Heap n A) v r →
    AtSize.Raw.get (suc n) (AtSize.pointer (suc n) (suc n) (inr r))
                            (AtSize.image (suc n) (suc n) (grow h v)) ≡
    weaken (AtSize.Raw.get n (AtSize.pointer n n r) (AtSize.image n n h))
  old-address n h v r = trans (AtSize.read (suc n) (suc n) (grow h v) (inr r))
                              (cong weaken (sym (AtSize.read n n h r)))
