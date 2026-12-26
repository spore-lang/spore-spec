{-# OPTIONS --safe --without-K #-}

-- Guarded computations as Cartesian lines indexed by observation depth.
-- The command type is a fixed small set. Replies may depend on commands.
-- Neither replies nor returned values need uniqueness of identity proofs.
module Cartesian.Guarded where

open import Foundation
open import PathRules using (Rules)
open import Task.Tree using (Signature; Command; Reply)
open import Purity.Partial using (Step; halt; tick; send)
open import Cartesian.Faces using (Dim; Cof; act-dim)
open import Cartesian.Filling using (Box)
open import Cartesian.Uniform
open import Cartesian.Container
open Box

private
  variable
    i j : Level
    X Y : Set

-- No observation is possible at depth zero, even for an empty result.
record Cut {i : Level} : Set i where
  constructor cut

zero-line : Line X i
El zero-line w t = Cut
res zero-line f e _ = cut

zero-kan : Kan {X} {i} zero-line
fill (zero-kan b) w t = cut
same (zero-kan b) w = refl
on-wall (zero-kan b) w t p = refl
natural (zero-kan b) f e = refl

module Model (R : Rules) (S : Signature) (commands : IsSet (Command S)) where
  data Head : Set where
    done delay : Head
    request : Command S → Head

  private
    Code : Head → Head → Set
    Code done done = ⊤
    Code delay delay = ⊤
    Code (request q) (request q′) = q ≡ q′
    Code _ _ = ⊥

    self : ∀ x → Code x x
    self done = tt
    self delay = tt
    self (request q) = refl

    decode : ∀ x y → Code x y → x ≡ y
    decode done done _ = refl
    decode delay delay _ = refl
    decode (request _) (request _) refl = refl

    prop : ∀ x y (a b : Code x y) → a ≡ b
    prop done done a b = refl
    prop delay delay a b = refl
    prop (request _) (request _) = commands

    recover : ∀ {x y} (p : x ≡ y) → decode x y (subst (Code x) p (self x)) ≡ p
    recover {done} refl = refl
    recover {delay} refl = refl
    recover {request _} refl = refl

    discrete-head : IsSet Head
    discrete-head {x} {y} p q =
      trans (sym (recover p)) (trans (cong (decode x y) (prop x y _ _)) (recover q))

    slots : Head → Set
    slots done = ⊤
    slots delay = ⊤
    slots (request q) = Reply S q

  module Node = Lift (container Head slots discrete-head)

  -- The immediate payload uses the current world. Both kinds of
  -- continuation live one step earlier, including every reply branch.
  choose : ∀ {ℓ} {Z : Set ℓ} → Z → Z → Head → Z
  choose a b done = a
  choose a b delay = b
  choose a b (request _) = b

  Next : Set i → Set i → Set i
  Next A B = Node.Value (choose A B)

  pack : ∀ {A B : Set i} → Step S A B → Next A B
  pack (halt a) = done , λ _ → a
  pack (tick b) = delay , λ _ → b
  pack (send q k) = request q , k

  unpack : ∀ {A B : Set i} → Next A B → Step S A B
  unpack (done , k) = halt (k tt)
  unpack (delay , k) = tick (k tt)
  unpack (request q , k) = send q k

  unpack-pack : ∀ {A B : Set i} (a : Step S A B) → unpack (pack a) ≡ a
  unpack-pack (halt a) = refl
  unpack-pack (tick b) = refl
  unpack-pack (send q k) = refl

  pack-unpack : ∀ {A B : Set i} (a : Next A B) → pack (unpack a) ≡ a
  pack-unpack (done , k) = refl
  pack-unpack (delay , k) = refl
  pack-unpack (request q , k) = refl

  Stage : ℕ → (ℕ → Line X i) → Line X i
  Stage zero A = zero-line
  Stage (suc n) A = Node.values (choose (A n) (Stage n A))

  branches : ∀ {A B : Line X i} → Kan A → Kan B → ∀ s → Kan (choose A B s)
  branches K L done = K
  branches K L delay = L
  branches K L (request _) = L

  stage-kan : ∀ {A : ℕ → Line X i} → (∀ n → Kan (A n)) → ∀ n → Kan (Stage n A)
  stage-kan K zero = zero-kan
  stage-kan {A = A} K (suc n) =
    Node.kan {A = choose (A n) (Stage n A)} R (branches (K n) (stage-kan K n))

  stage-laws : ∀ {A : ℕ → Line X i} → (∀ n → Laws (A n)) → ∀ n → Laws (Stage n A)
  unit (stage-laws l zero) w t a = refl
  comp (stage-laws l zero) f g p q a = refl
  stage-laws {A = A} l (suc n) = Node.laws {A = choose (A n) (Stage n A)} R λ where
    done → l n
    delay → stage-laws l n
    (request _) → stage-laws l n

  -- The two input changes share the same dimension substitution. The
  -- restriction of the result need not be the identity.
  module Layer {X Y i j} {d : Index X Y}
               {A B : Line X i} {A′ B′ : Line Y j}
               (a : Change d A A′) (b : Change d B B′) where
    fields : ∀ s → Change d (choose A B s) (choose A′ B′ s)
    fields done = a
    fields delay = b
    fields (request _) = b

    module M = Node.Map fields

    law : ∀ {K : Kan A} {L : Kan B} {K′ : Kan A′} {L′ : Kan B′} →
          Preserves a K K′ → Preserves b L L′ →
          Preserves M.action (Node.kan {A = choose A B} R (branches K L))
                             (Node.kan {A = choose A′ B′} R (branches K′ L′))
    law {K} {L} {K′} {L′} p q =
      M.preserves R {K = branches K L} {L = branches K′ L′} λ where
        done → p
        delay → q
        (request _) → q

  module Time {X i} {A : ℕ → Line X i} (down : ∀ n → Change fixed (A (suc n)) (A n)) where
    drop : ∀ n → Change fixed (Stage (suc n) A) (Stage n A)
    apply (drop zero) w e a = cut
    drop (suc n) = Layer.M.action (down n) (drop n)

    square : (∀ n → Square (down n)) → ∀ n → Square (drop n)
    square h zero f e a = refl
    square h (suc n) = Node.square R (Layer.fields (down n) (drop n)) λ where
      done → h n
      delay → square h n
      (request _) → square h n

    -- The commuting square at *every* depth, not a collection of
    -- unrelated fillers. The input hypothesis concerns only payloads.
    coherent : (K : ∀ n → Kan (A n)) →
               (∀ n → Preserves (down n) (K (suc n)) (K n)) →
               ∀ n → Preserves (drop n) (stage-kan K (suc n)) (stage-kan K n)
    coherent K law zero m w e = refl
    coherent K law (suc n) =
      Layer.law (down n) (drop n) {K = K (suc n)} {L = stage-kan K (suc n)}
                 {K′ = K n} {L′ = stage-kan K n} (law n) (coherent K law n)

    record Cone (w : World X) (t : Coord w) : Set i where
      field
        observe : (n : ℕ) → El (Stage n A) w t
        truncate : ∀ n → apply (drop n) w refl (observe (suc n)) ≡ observe n
    open Cone

    -- Dimension restriction acts on the whole cone. The square above
    -- supplies exactly the compatibility needed at adjacent depths.
    restrict-cone : (∀ n → Square (down n)) → ∀ {w v} (f : w ⇒ v) {t u} →
                    act-dim (ren f) t ≡ u → Cone w t → Cone v u
    observe (restrict-cone h f e c) n = res (Stage n A) f e (observe c n)
    truncate (restrict-cone h f e c) n =
      trans (square h n f e (observe c (suc n))) (cong (res (Stage n A) f e) (truncate c n))

    -- If the caps and walls form a compatible sequence, so do the
    -- answers, for arbitrary finite depth and any target coordinate.
    module Limit {r : Dim X} {φ : Cof X} (K : ∀ n → Kan (A n))
                 (law : ∀ n → Preserves (down n) (K (suc n)) (K n))
                 (b : ∀ n → Tube (Stage n A) r φ)
                 (compatible : ∀ n → Matches (drop n) (b (suc n)) (b n)) where
      solution : ∀ w t → Cone w t
      observe (solution w t) n = fill (stage-kan K n (b n)) w t
      truncate (solution w t) n = coherent K law n (compatible n) w refl

      cap-law : ∀ w n → observe (solution w (start r w)) n ≡ cap (box (b n) w)
      cap-law w n = same (stage-kan K n (b n)) w

      wall-law : ∀ w t p n → observe (solution w t) n ≡ wall (box (b n) w) t p
      wall-law w t p n = on-wall (stage-kan K n (b n)) w t p

      natural-law : (h : ∀ n → Square (down n)) → ∀ {w v} (f : w ⇒ v) {t u}
                    (e : act-dim (ren f) t ≡ u) n →
                    observe (restrict-cone h f e (solution w t)) n ≡ observe (solution v u) n
      natural-law h f e n = natural (stage-kan K n (b n)) f e

  module Dimensions {X Y i} {A : ℕ → Line X i} (δ : X → Dim Y)
                    (K : ∀ n → Kan (A n)) (H : ∀ n → Kan (reindex δ (A n)))
                    (stable : ∀ n → Preserves (restriction δ (A n)) (K n) (H n)) where
    -- Run the algorithm on the reindexed line, starting with the
    -- reindexed payload's own operations.
    again : ∀ n → Kan (reindex δ (Stage n A))
    at-head : ∀ n s → Kan (reindex δ (choose (A n) (Stage n A) s))
    again zero = zero-kan
    again (suc n) = Node.kan {A = λ s → reindex δ (choose (A n) (Stage n A) s)} R (at-head n)
    at-head n done = H n
    at-head n delay = again n
    at-head n (request _) = again n

    commute : ∀ n → Preserves (restriction δ (Stage n A)) (stage-kan K n) (again n)
    commute zero m w refl = refl
    commute (suc n) =
      Node.Substitute.stable {A = choose (A n) (Stage n A)} δ R
        {K = branches (K n) (stage-kan K n)} {H = at-head n} λ where
          done → stable n
          delay → commute n
          (request _) → commute n

    substitute : ∀ n {r φ} (b : Tube (Stage n A) r φ) w t →
                 fill (stage-kan K n b) (pull δ w) t ≡
                 fill (again n (Pull.tube δ b)) w t
    substitute n b w t = commute n (Pull.matches δ b) w refl
