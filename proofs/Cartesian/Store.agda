{-# OPTIONS --safe --without-K #-}

-- A heap of closures after closure conversion. Each entry holds a
-- code label, the addresses of its free references, and a separate
-- environment of captured values. Cycles live in the graph of addresses.
module Cartesian.Store where

open import Foundation hiding (here)
open import Cartesian.Container using (Container; IsSet; container)
open import Cartesian.Coherence using (module Functions)
open import Cartesian.Execution using (Program; Step; tick; halt)
open import PathRules using (Rules)

private
  variable
    n : ℕ
    X Y : Set

  -- Discreteness is only needed for control and addresses.
  Decide : Set → Set
  Decide X = (a b : X) → Dec (a ≡ b)

  normalize : ∀ {x y : X} → Dec (x ≡ y) → x ≡ y → x ≡ y
  normalize (yes p) _ = p
  normalize (no n) q = abort (n q)

  unique : ∀ {x y : X} (d : Dec (x ≡ y)) (p q : x ≡ y) → normalize d p ≡ normalize d q
  unique (yes _) p q = refl
  unique (no n) p q = abort (n p)

  decided : Decide X → IsSet X
  decided {X} d {x} {y} p q =
    trans (sym (recover p)) (trans (cong (trans (sym loop)) (unique (d x y) p q)) (recover q))
    where
      loop = normalize (d x x) refl
      cancel : ∀ {y} (p : x ≡ y) → trans (sym p) p ≡ refl
      cancel refl = refl
      recover : ∀ {y} (e : x ≡ y) → trans (sym loop) (normalize (d x y) e) ≡ e
      recover refl = cancel loop

  nat : Decide ℕ
  nat zero zero = yes refl
  nat zero (suc _) = no λ ()
  nat (suc _) zero = no λ ()
  nat (suc x) (suc y) with nat x y
  ... | yes p = yes (cong suc p)
  ... | no n = no λ { refl → n refl }

  bit : Decide Bool
  bit false false = yes refl
  bit false true = no λ ()
  bit true false = no λ ()
  bit true true = yes refl

  pair : ∀ {A : Set} {B : A → Set} → IsSet A → (∀ a → IsSet (B a)) → IsSet (Σ A B)
  pair {A} {B} base fibre {a = a , b} refl q = recover q
    where
      combine : ∀ {a′ b′} (e : a ≡ a′) → subst B e b ≡ b′ → (a , b) ≡ (a′ , b′)
      combine refl refl = refl

      split : ∀ {x} (p : (a , b) ≡ x) →
              Σ (a ≡ fst x) λ e → Σ (subst B e b ≡ snd x) λ u →
              combine e u ≡ p
      split refl = refl , refl , refl

      recover : (p : (a , b) ≡ (a , b)) → refl ≡ p
      recover p with split p
      ... | e , u , r with base e refl
      ... | refl with fibre a u refl
      ... | refl = r

  arrow : (R : Rules) → IsSet Y → IsSet (X → Y)
  arrow R h {a = f} p q = Functions.Paths.unique R f p q λ x → h _ _

-- The newest cell has index zero. There is no address in the empty heap.
Slot : ℕ → Set
Slot zero = ⊥
Slot (suc n) = ⊤ ⊎ Slot n

equal : ∀ n → Decide (Slot n)
equal (suc n) (inl _) (inl _) = yes refl
equal (suc n) (inl _) (inr _) = no λ ()
equal (suc n) (inr _) (inl _) = no λ ()
equal (suc n) (inr x) (inr y) with equal n x y
... | yes p = yes (cong inr p)
... | no m = no λ { refl → m refl }

slot-set : ∀ n → IsSet (Slot n)
slot-set n = decided (equal n)

-- The active register is separate from every allocated cell.
Register : ℕ → Set
Register n = ⊤ ⊎ Slot n

here : Register n
here = inl tt

-- Rename the older address variables under an allocation binder.
extend : (X → Slot n) → ⊤ ⊎ X → Slot (suc n)
extend ptr (inl _) = inl tt
extend ptr (inr x) = inr (ptr x)

-- An ordinary functional update. Lookup at an alias sees the write.
module Update {i} {n} {A : Set i} (h : Slot n → A) (r : Slot n) (a : A) where
  put : Slot n → A
  put s with equal n r s
  ... | yes _ = a
  ... | no _ = h s

  alias : ∀ s → r ≡ s → put s ≡ a
  alias s e with equal n r s
  ... | yes _ = refl
  ... | no b = abort (b e)

  frame : ∀ s → ¬ (r ≡ s) → put s ≡ h s
  frame s b with equal n r s
  ... | yes p = abort (b p)
  ... | no _ = refl

record Layout : Set₁ where
  field
    Code : Set
    discrete : IsSet Code
    Links Fields : Code → Set

module Machine (R : Rules) (L : Layout) where
  open Layout L
  private
    variable
      i j : Level
      A : Set i
      B : Set j

  -- Links and Fields are the free address and value variables of each
  -- piece of code. Code can be shared by closures with different captures.
  Entry : Set → Set
  Entry V = Σ Code λ c → Links c → V

  Closure : Set → Set i → Set i
  Closure V A = Σ (Entry V) λ e → Fields (fst e) → A

  rename : (X → Y) → (A → B) → Closure X A → Closure Y B
  rename f g ((c , links) , fields) = (c , f ∘ links) , g ∘ fields

  Heap : ℕ → Set i → Set i
  Heap n A = Slot n → Closure (Slot n) A

  -- Allocate a value formed in the old world. Every old closure,
  -- including the initial value, keeps its code and captured values.
  weaken : Closure (Slot n) A → Closure (Slot (suc n)) A
  weaken = rename inr id

  grow : Heap n A → Closure (Slot n) A → Heap (suc n) A
  grow h v (inl _) = weaken v
  grow h v (inr s) = weaken (h s)

  old : ∀ {i n} {A : Set i} (h : Heap n A) v r → grow h v (inr r) ≡ weaken (h r)
  old h v r = refl

  fresh : ∀ {i n} {A : Set i} (h : Heap n A) v → grow h v (inl tt) ≡ weaken v
  fresh h v = refl

  Frame : Set
  Frame = Σ ℕ λ n → Bool × (Register n → Entry (Slot n))

  Place : Frame → Set
  Place (n , arg , regs) = Σ (Register n) λ r → Fields (fst (regs r))

  private
    small : IsSet Frame
    small = pair (decided nat) λ n → pair (decided bit) λ _ →
            arrow R (pair discrete λ _ → arrow R (slot-set n))

  -- A whole live machine is a single shape plus its captured values.
  -- The number of cells is part of the shape, not a global parameter.
  memory : Container
  memory = container Frame Place small

  Template : Code → Set → Set
  Template c V = Closure V (Fields c)

  data Source (c : Code) : Set where
    close : Template c (Links c) → Source c
    fetch : Links c → Source c

  -- A tail-call fragment with a Boolean argument. A callee can capture
  -- any number of addresses. Only the continuation can name a fresh cell.
  data Instruction (c : Code) : Set where
    finish : Instruction c
    call : Links c → Bool → Instruction c
    write : Links c → Source c → Template c (Links c) → Instruction c
    allocate : Source c → Template c (⊤ ⊎ Links c) → Instruction c

  Body : Set
  Body = (c : Code) → Bool → Instruction c

  module AtState (n : ℕ) (arg : Bool) (regs : Register n → Entry (Slot n)) where
    shape : Frame
    shape = n , arg , regs

    c = fst (regs here)
    ptr = snd (regs here)

    -- Symbolically label every live value by its current position.
    load : Register n → Closure (Slot n) (Place shape)
    load r = regs r , λ j → r , j

    store : Heap n (Place shape)
    store s = load (inr s)

    source : Source c → Closure (Slot n) (Place shape)
    source (close v) = rename ptr (here ,_) v
    source (fetch x) = store (ptr x)

    commit : ∀ {m} → Bool → Closure (Slot m) (Place shape) → Heap m (Place shape) → Step memory shape
    commit {m} b k h = tick (m , b , fst ∘ next) (λ { (r , j) → snd (next r) j })
      where
        next : Register m → Closure (Slot m) (Place shape)
        next (inl _) = k
        next (inr s) = h s

    execute : Instruction c → Step memory shape
    execute finish = halt
    execute (call x b) = commit {n} b (store (ptr x)) store
    execute (write x v k) = commit {n} arg (rename ptr (here ,_) k)
      (Update.put {n = n} store (ptr x) (source v))
    execute (allocate v k) = commit {suc n} arg (rename (extend ptr) (here ,_) k) (grow store (source v))

  program : Body → Program memory
  program body (n , arg , regs) = AtState.execute n arg regs (body (fst (regs here)) arg)
