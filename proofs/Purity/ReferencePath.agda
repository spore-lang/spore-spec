{-# OPTIONS --safe --cubical=compatible #-}

-- A handle pairs a physical slot with a pure equivalence from the
-- carrier stored at that slot to the type presented to the client.
-- Neither a heap nor its contents participate in transport.
module Purity.ReferencePath where

open import Agda.Primitive using (Level)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import PathRules using (Rules; module Derived)

module Handles (R : Rules) where
  open Rules R
  open Derived R using (congruence; IsContr; id-to-path; path-to-id; round-path)

  private
    variable
      i j : Level
      A B : Set i

  reverse : {x y : A} → Path x y → Path y x
  reverse {x = x} p = induction (λ y _ → Path y x) (constant x) p

  private
    chain : {x y z : A} → Path x y → Path y z → Path x z
    chain {x = x} p q = transport (Path x) q p

  -- Contractible fibres give exactly the equivalence data of S-glue.
  Fiber : (A → B) → B → Set _
  Fiber {A = A} f y = Σ A λ x → Path (f x) y

  Equiv : Set i → Set i → Set i
  Equiv X Y = Σ (X → Y) λ f → (y : Y) → IsContr (Fiber f y)

  identity : (X : Set i) → Equiv X X
  identity X = (λ x → x) , λ y → (y , constant y) , contract
    where
      contract : ∀ {y} (w : Fiber (λ (x : X) → x) y) → Path (y , constant y) w
      contract (x , p) = induction (λ y q → Path {A = Fiber (λ z → z) y} (y , constant y) (x , q))
                                   (constant (x , constant x)) p

  backward : Equiv A B → B → A
  backward e y = fst (fst (snd e y))

  section : (e : Equiv A B) (y : B) → Path (fst e (backward e y)) y
  section e y = snd (fst (snd e y))

  retract : (e : Equiv A B) (x : A) → Path (backward e (fst e x)) x
  retract e x = congruence fst (snd (snd e (fst e x)) (x , constant (fst e x)))

  coe : Path A B → A → B
  coe = transport (λ X → X)

  -- Naturality for *any* pure family of observables. Both reflexivity
  -- steps are propositional, as they are for Path.transport in Spore.
  natural : (F G : Set i → Set j) (f : ∀ X → F X → G X)
            {X Y : Set i} (p : Path X Y) (r : F X) →
            Path (f Y (transport F p r)) (transport G p (f X r))
  natural F G f {X} p r =
    induction (λ Y q → Path (f Y (transport F q r)) (transport G q (f X r)))
              (chain (congruence (f X) (transport-refl F r)) (reverse (transport-refl G (f X r)))) p

  module World {i} (Slot : Set) (Cell : Slot → Set i) where
    Handle : Set i → Set i
    Handle X = Σ Slot λ s → Equiv (Cell s) X

    direct : (s : Slot) → Handle (Cell s)
    direct s = s , identity (Cell s)

    move : ∀ {X Y} → Path X Y → Handle X → Handle Y
    move = transport Handle

    location : ∀ {X Y} (p : Path X Y) (r : Handle X) → Path (fst (move p r)) (fst r)
    location {X} p r = induction (λ _ q → Path (fst (move q r)) (fst r))
                                 (congruence fst (transport-refl Handle r)) p

    via-id : ∀ {X Y} → X ≡ Y → Handle X → Handle Y
    via-id refl r = r

    agrees : ∀ {X Y} (p : Path X Y) (r : Handle X) →
             Path (via-id (path-to-id p) r) (move p r)
    agrees {X} p r = chain (step (path-to-id p)) (congruence (λ q → move q r) (round-path p))
      where
        step : ∀ {Y} (q : X ≡ Y) → Path (via-id q r) (move (id-to-path q) r)
        step refl = reverse (transport-refl Handle r)

    module Access (Heap : Set i) (get : (s : Slot) → Heap → Cell s)
                  (set : (s : Slot) → Cell s → Heap → Heap) where
      read : ∀ {X} → Handle X → Heap → X
      read (s , e) h = fst e (get s h)

      write : ∀ {X} → Handle X → X → Heap → Heap
      write (s , e) y h = set s (backward e y) h

      read-move : ∀ {X Y} (p : Path X Y) (r : Handle X) h →
                  Path (read (move p r) h) (coe p (read r h))
      read-move p r h = natural Handle (λ X → X) (λ _ v → read v h) p r

      -- The square is stated forward so it can also be used with a
      -- specified forward computation path for a particular equivalence.
      write-move : ∀ {X Y} (p : Path X Y) (r : Handle X) x h →
                   Path (write (move p r) (coe p x) h) (write r x h)
      write-move {X} p r x h =
        induction (λ _ q → Path (write (move q r) (coe q x) h) (write r x h))
          (chain (congruence (λ v → write v (coe (constant X) x) h) (transport-refl Handle r))
                 (congruence (λ y → write r y h) (transport-refl (λ Z → Z) x))) p

      write-back : ∀ {X Y} (p : Path X Y) (r : Handle X) y h →
                   Path (write (move p r) y h) (write r (coe (reverse p) y) h)
      write-back {X} p r y h =
        induction (λ Y q → (z : Y) → Path (write (move q r) z h) (write r (coe (reverse q) z) h))
                  base p y
        where
          back : Path (reverse (constant X)) (constant X)
          back = induction-refl (λ Y _ → Path Y X) (constant X)
          base : ∀ z → Path (write (move (constant X) r) z h)
                            (write r (coe (reverse (constant X)) z) h)
          base z = chain (congruence (λ v → write v z h) (transport-refl Handle r))
            (reverse (congruence (λ x → write r x h)
              (chain (congruence (λ q → coe q z) back) (transport-refl (λ Z → Z) z))))

      module Laws (get-set : ∀ s x h → get s (set s x h) ≡ x) where
        -- Aliases may expose different types. The conversion runs
        -- backward through the writer, then forward through the reader.
        alias : ∀ {X Y} s (e : Equiv (Cell s) X) (d : Equiv (Cell s) Y) x h →
                Path (read (s , d) (write (s , e) x h)) (fst d (backward e x))
        alias s e d x h = congruence (fst d) (id-to-path (get-set s (backward e x) h))

        read-write : ∀ {X} (r : Handle X) x h → Path (read r (write r x h)) x
        read-write (s , e) x h = chain (alias s e e x h) (section e x)

        see-forward : ∀ {X Y} (p : Path X Y) (r : Handle X) x h →
                      Path (read (move p r) (write r x h)) (coe p x)
        see-forward p r x h =
          chain (read-move p r (write r x h)) (congruence (coe p) (read-write r x h))

        see-backward : ∀ {X Y} (p : Path X Y) (r : Handle X) y h →
                       Path (read r (write (move p r) y h)) (coe (reverse p) y)
        see-backward p r y h =
          chain (congruence (read r) (write-back p r y h)) (read-write r (coe (reverse p) y) h)
