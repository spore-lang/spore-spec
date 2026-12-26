{-# OPTIONS --safe --without-K #-}

module Purity.Reference where

open import Foundation
open import PathRules using (Rules; module Derived)
open import Purity.ReferencePath using (module Handles)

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

  -- Decompose at a known non-empty world without cancelling two list
  -- constructors in an index. Cubical reduction must also work on
  -- transported heaps and addresses.
  private
    data Layer (a : Ty) (Γ : List Ty) : Heap (a ∷ Γ) → Set i where
      cells : (x : El a) (h : Heap Γ) → Layer a Γ (new x h)

    Layers : (Γ : List Ty) → Heap Γ → Set i
    Layers [] h = Heap []
    Layers (a ∷ Γ) h = Layer a Γ h

    split : (h : Heap Γ) → Layers Γ h
    split empty = empty
    split (new x h) = cells x h

    data Index (a : Ty) (Γ : List Ty) : ∀ {b} → Ref (a ∷ Γ) b → Set i where
      top : Index a Γ newest
      below : (r : Ref Γ b) → Index a Γ (older r)

    Indices : (Γ : List Ty) → Ref Γ b → Set i
    Indices {b} [] r = Ref [] b
    Indices (a ∷ Γ) r = Index a Γ r

    index : (r : Ref Γ b) → Indices Γ r
    index newest = top
    index (older r) = below r

  get : Ref Γ a → Heap Γ → El a
  get newest h with split h
  ... | cells x _ = x
  get (older r) h with split h
  ... | cells _ rest = get r rest

  set : Ref Γ a → El a → Heap Γ → Heap Γ
  set newest x h with split h
  ... | cells _ rest = new x rest
  set (older r) x h with split h
  ... | cells y rest = new y (set r x rest)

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
  read-after-write newest x h with split h
  ... | cells _ _ = refl
  read-after-write (older r) x h with split h
  ... | cells _ rest = read-after-write r x rest

  alias : (r s : Ref Γ a) → r ≡ s → (x : El a) (h : Heap Γ) → get s (set r x h) ≡ x
  alias r .r refl = read-after-write r

  overwrite : (r : Ref Γ a) (x y : El a) (h : Heap Γ) →
              set r y (set r x h) ≡ set r y h
  overwrite newest x y h with split h
  ... | cells _ _ = refl
  overwrite (older r) x y h with split h
  ... | cells z rest = cong (new z) (overwrite r x y rest)

  offset : Ref Γ a → ℕ
  offset newest = zero
  offset (older r) = suc (offset r)

  frame : (r : Ref Γ a) (s : Ref Γ b) → ¬ (offset r ≡ offset s) →
          (x : El a) (h : Heap Γ) → get s (set r x h) ≡ get s h
  frame newest s disjoint x h with index s | split h
  ... | top | _ = abort (disjoint refl)
  ... | below _ | cells _ _ = refl
  frame (older r) s disjoint x h with index s | split h
  ... | top | cells _ _ = refl
  ... | below t | cells _ rest = frame r t (disjoint ∘ cong suc) x rest

  -- A position is finite even if the codes have higher paths. Recover
  -- its storage type and typed pointer from the world, never from a cast.
  Slot : List Ty → Set
  Slot [] = ⊥
  Slot (_ ∷ Γ) = ⊤ ⊎ Slot Γ

  -- The address component is a set independently of whether Ty or
  -- any of its carriers is a set. This does not apply to the handle.
  private
    Code : (Γ : List Ty) → Slot Γ → Slot Γ → Set
    Code (_ ∷ Γ) (inl _) (inl _) = ⊤
    Code (_ ∷ Γ) (inr s) (inr t) = Code Γ s t
    Code (_ ∷ Γ) _ _ = ⊥

    self : ∀ Γ s → Code Γ s s
    self (_ ∷ Γ) (inl _) = tt
    self (_ ∷ Γ) (inr s) = self Γ s

    decode : ∀ Γ s t → Code Γ s t → s ≡ t
    decode (_ ∷ Γ) (inl _) (inl _) _ = refl
    decode (_ ∷ Γ) (inr s) (inr t) e = cong inr (decode Γ s t e)

    recover : ∀ Γ s → decode Γ s s (self Γ s) ≡ refl
    recover (_ ∷ Γ) (inl _) = refl
    recover (_ ∷ Γ) (inr s) = cong (cong inr) (recover Γ s)

    unique : ∀ Γ s t (x y : Code Γ s t) → x ≡ y
    unique (_ ∷ Γ) (inl _) (inl _) _ _ = refl
    unique (_ ∷ Γ) (inr s) (inr t) = unique Γ s t

  discrete : ∀ Γ {s t : Slot Γ} (p q : s ≡ t) → p ≡ q
  discrete Γ {s} {t} refl q =
    trans (sym (recover Γ s))
      (trans (cong (decode Γ s s) (unique Γ s s (self Γ s) (subst (Code Γ s) q (self Γ s)))) (round q))
    where
      round : ∀ {t} (e : s ≡ t) → decode Γ s t (subst (Code Γ s) e (self Γ s)) ≡ e
      round refl = recover Γ s

  tag : (Γ : List Ty) → Slot Γ → Ty
  tag (a ∷ Γ) (inl _) = a
  tag (a ∷ Γ) (inr s) = tag Γ s

  pointer : (Γ : List Ty) (s : Slot Γ) → Ref Γ (tag Γ s)
  pointer (a ∷ Γ) (inl _) = newest
  pointer (a ∷ Γ) (inr s) = older (pointer Γ s)

  module Views (R : Rules) where
    open Rules R using (Path)
    open Handles R

    module AtWorld (Δ : List Ty) where
      open World (Slot Δ) (El ∘ tag Δ) public
      open Access (Heap Δ) (λ s → get (pointer Δ s)) (λ s → set (pointer Δ s)) public
      open Laws (λ s → read-after-write (pointer Δ s)) public

      position : ∀ {X} → Handle X → ℕ
      position r = offset (pointer Δ (fst r))

      stable : ∀ {X Y} (p : Path X Y) (r : Handle X) → Path (position (move p r)) (position r)
      stable p r = Derived.congruence R (λ s → offset (pointer Δ s)) (location p r)

      disjoint : ∀ {X Y} (r : Handle X) (s : Handle Y) → ¬ (position r ≡ position s) →
                 ∀ x h → read s (write r x h) ≡ read s h
      disjoint (r , e) (s , d) neq x h =
        cong (fst d) (frame (pointer Δ r) (pointer Δ s) neq (backward e x) h)

      last-write : ∀ {X} (r : Handle X) x y h → write r y (write r x h) ≡ write r y h
      last-write (r , e) x y h = overwrite (pointer Δ r) (backward e x) (backward e y) h

    no-initial-handle : ∀ {X} → ¬ AtWorld.Handle [] X
    no-initial-handle (() , _)

    module Allocate (Δ : List Ty) (b : Ty) where
      module Old = AtWorld Δ
      module New = AtWorld (b ∷ Δ)

      allocated : New.Handle (El b)
      allocated = New.direct (inl tt)

      initial : ∀ x h → New.read allocated (new x h) ≡ x
      initial x h = refl

      keep : ∀ {X} → Old.Handle X → New.Handle X
      keep (s , e) = inr s , e

      commute : ∀ {X Y} (p : Path X Y) (r : Old.Handle X) →
                Path (keep (Old.move p r)) (New.move p (keep r))
      commute = natural Old.Handle New.Handle (λ _ → keep)

      old-read : ∀ {X} (r : Old.Handle X) x h → New.read (keep r) (new x h) ≡ Old.read r h
      old-read (s , e) x h = refl

      old-write : ∀ {X} (r : Old.Handle X) y x h →
                  New.write (keep r) y (new x h) ≡ new x (Old.write r y h)
      old-write (s , e) y x h = refl

      fresh-offset : ∀ {X} (r : Old.Handle X) → ¬ (New.position (keep r) ≡ New.position allocated)
      fresh-offset r ()

    -- Existing typed references embed without changing either operation.
    expose : Ref Γ a → AtWorld.Handle Γ (El a)
    expose (newest {a} {Γ}) = Allocate.allocated Γ a
    expose (older {Γ = Γ} {b = b} r) = Allocate.keep Γ b (expose r)

    read-expose : ∀ (r : Ref Γ a) h → AtWorld.read Γ (expose r) h ≡ get r h
    read-expose newest h with split h
    ... | cells _ _ = refl
    read-expose (older {Γ = Γ} {b = b} r) h with split h
    ... | cells x rest = trans (Allocate.old-read Γ b (expose r) x rest) (read-expose r rest)

    write-expose : ∀ (r : Ref Γ a) x h → AtWorld.write Γ (expose r) x h ≡ set r x h
    write-expose newest x h with split h
    ... | cells _ _ = refl
    write-expose (older {Γ = Γ} {b = b} r) x h with split h
    ... | cells z rest = trans (Allocate.old-write Γ b (expose r) x z rest) (cong (new z) (write-expose r x rest))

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
