{-# OPTIONS --safe --without-K #-}

module Purity.Reference where

open import Foundation

-- A single run owns a typed store. Ty names the element types present in
-- the run, El gives their carriers. Changing the type of one existing cell
-- would invalidate all outstanding addresses, so set preserves the world.
module Store {i} (Ty : Set i) (El : Ty → Set i) where
  private
    variable
      Γ : List Ty
      a b : Ty

  data Ref : List Ty → Ty → Set i where
    newest : Ref (a ∷ Γ) a
    older : Ref Γ a → Ref (b ∷ Γ) a

  data Heap : List Ty → Set i where
    empty : Heap []
    new : El a → Heap Γ → Heap (a ∷ Γ)

  get : Ref Γ a → Heap Γ → El a
  get newest (new x _) = x
  get (older r) (new _ h) = get r h

  set : Ref Γ a → El a → Heap Γ → Heap Γ
  set newest x (new _ h) = new x h
  set (older r) x (new y h) = new y (set r x h)

  -- A fresh cell cannot be fabricated before allocation, and extending a
  -- world preserves the meaning of every address previously in scope.
  closed : ¬ Ref [] a
  closed ()

  fresh : (x : El a) (h : Heap Γ) → get newest (new {a = a} x h) ≡ x
  fresh x h = refl

  extends : (r : Ref Γ a) (x : El b) (h : Heap Γ) →
            get (older r) (new {a = b} x h) ≡ get r h
  extends r x h = refl

  read-after-write : (r : Ref Γ a) (x : El a) (h : Heap Γ) → get r (set r x h) ≡ x
  read-after-write newest x (new _ h) = refl
  read-after-write (older r) x (new y h) = read-after-write r x h

  alias : (r s : Ref Γ a) → r ≡ s → (x : El a) (h : Heap Γ) → get s (set r x h) ≡ x
  alias r .r refl = read-after-write r

  overwrite : (r : Ref Γ a) (x y : El a) (h : Heap Γ) →
              set r y (set r x h) ≡ set r y h
  overwrite newest x y (new _ h) = refl
  overwrite (older r) x y (new z h) = cong (new z) (overwrite r x y h)

  offset : Ref Γ a → ℕ
  offset newest = zero
  offset (older r) = suc (offset r)

  frame : (r : Ref Γ a) (s : Ref Γ b) → ¬ (offset r ≡ offset s) →
          (x : El a) (h : Heap Γ) → get s (set r x h) ≡ get s h
  frame newest newest disjoint x h = abort (disjoint refl)
  frame newest (older s) disjoint x (new _ h) = refl
  frame (older r) newest disjoint x (new _ h) = refl
  frame (older r) (older s) disjoint x (new _ h) =
    frame r s (disjoint ∘ cong suc) x h

  -- Erasure can drop the value passed to a callee. The store change made
  -- when evaluating that argument remains visible to the continuation.
  module Erased {Γ : List Ty} {A B : Set i} (arg : Heap Γ → A × Heap Γ)
                (body : A → Heap Γ → B) (compact : Heap Γ → B)
                (unused : ∀ x h → body x h ≡ compact h) where
    original : Heap Γ → B
    original h = body (fst (arg h)) (snd (arg h))

    compiled : Heap Γ → B
    compiled h = compact (snd (arg h))

    preserves : ∀ h → original h ≡ compiled h
    preserves h with arg h
    ... | x , next = unused x next

-- Two reads of the same reference need not have interchangeable results.
-- The earlier snapshot survives, but erasing the write is observable.
module Counter where
  open Store ⊤ (λ _ → ℕ)
  world = tt ∷ []
  r : Ref world tt
  r = newest

  start : Heap world
  start = new 10 empty

  tick : Heap world → ℕ × Heap world
  tick h = let n = suc (get r h) in n , set r n h

  module Call = Erased tick (λ _ → get r) (get r) (λ _ _ → refl)

  cannot-skip : ¬ (Call.compiled start ≡ get r start)
  cannot-skip ()

  twice : fst (tick start) + fst (tick (snd (tick start))) ≡ 23
  twice = refl
