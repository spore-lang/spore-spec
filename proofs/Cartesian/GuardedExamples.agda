{-# OPTIONS --safe --without-K #-}

-- A small genuinely moving presentation. Reindexing to the right
-- endpoint switches the interpretation of Bool. No De Morgan operations.
module Cartesian.GuardedExamples where

open import Foundation
open import Cartesian.Faces
open import Cartesian.Filling using (Box)
open import Cartesian.Uniform
open import Cartesian.Guarded
import Cartesian.GuardedLimit as Limit
open import Cartesian.Container using (IsSet)
open import Task.Tree using (Signature; Command; signature)
open import Purity.Partial using (Step; halt; tick; send)
open import PathRules using (Rules; module Derived)
open Box

private
  variable
    i : Level
    X Y : Set

-- Compare a single layer with the existing machine semantics.
module Presentation (R : Rules) (S : Signature) (commands : IsSet (Command S)) where
  open Model R S commands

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

label : Dim X → Bool → Bool
label (end true) true = false
label (end true) false = true
label (end false) b = b
label (var _) b = b

twice : (t : Dim X) (b : Bool) → label t (label t b) ≡ b
twice (end true) false = refl
twice (end true) true = refl
twice (end false) b = refl
twice (var _) b = refl

bits : Line X lzero
El bits _ _ = Bool
res bits f {t} {u} e b = label u (label t b)

lawful : Laws {X = X} bits
unit lawful w t b = twice t b
comp lawful f g {t} {u} {h} p q b = cong (label h) (twice u (label t b))

-- Compare every section to the value at the fresh coordinate.
bits-kan : Kan {X = X} bits
fill (bits-kan {r = r} b) w t = label t (label (start r w) (cap (box b w)))
same (bits-kan {r = r} b) w = twice (start r w) _
on-wall (bits-kan {r = r} {φ = φ} b) w t h =
  trans (cong (label t) (trans (cong (label (start r w))
    (sym (trans (side (start r w)) (attach (box b w) h)))) (twice (start r w) _))) (side t)
  where
    z = var (bound tt)
    side : ∀ s → label s (wall (box b (fresh w)) z (extend φ w h)) ≡ wall (box b w) s h
    side s = wall-res b (use s) {z} refl (extend φ w h) h
natural (bits-kan {r = r} b) {w} {v} f {t} {u} e =
  cong (label u) (trans (twice t _) (trans (sym (twice (start r v) _))
                                        (cong (label (start r v)) (base-res b f))))

-- The time-independent base diagram has identity restriction in depth.
previous : Change {X = X} fixed bits bits
apply previous w refl b = b

prev-law : Preserves {X = X} previous bits-kan bits-kan
prev-law {r = r} m w {t} refl = cong (λ x → label t (label (start r w) x)) (caps m w)

sub-law : (δ : X → Dim Y) → Preserves (restriction δ bits) bits-kan bits-kan
sub-law δ {end a} m w {t} refl = cong (λ x → label t (label (end {X = Names w} a) x)) (caps m w)
sub-law δ {var a} m w {t} refl = cong (λ x → label t (label (start (δ a) w) x)) (caps m w)

module Run (R : Rules) where
  -- One command, two replies. Command identity is a set.
  private
    contract : ∀ {a b : ⊤} (p : a ≡ b) → p ≡ refl
    contract refl = refl

    commands : IsSet ⊤
    commands p q = trans (contract p) (sym (contract q))

    protocol = signature ⊤ (λ _ → Bool)

  open Model R protocol commands

  A : ℕ → Line Bool lzero
  A n = bits

  K : ∀ n → Kan (A n)
  K _ = bits-kan

  module T = Time {A = A} (λ _ → previous)
  module D = Dimensions {A = A} (λ _ → var tt) K (λ _ → bits-kan)
                        (λ _ → sub-law (λ _ → var tt))

  -- The request and silent step survive. Each reply's return value
  -- crosses the line exactly once. The computation is by reduction.
  program : (w : World Bool) → El (Stage 3 A) w (end false)
  program w = request tt , λ b → delay , λ _ → done , λ _ → b

  module Move = Operations (stage-kan K 3)
  input : Tube (Stage 3 A) (end false) Move.vacant
  input = Move.empty-tube program (λ _ → refl)

  transported : Move.coerce input (end true) generic ≡
                (request tt , λ b → delay , λ _ → done , λ _ → label (end {X = Bool} true) b)
  transported = refl

  -- An infinite silent run, including the empty observation.
  spin : ∀ n w t → El (Stage n A) w t
  spin zero w t = cut
  spin (suc n) w t = delay , λ _ → spin n w t

  spin-res : ∀ n {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u) →
             res (Stage n A) f e (spin n w t) ≡ spin n v u
  spin-res zero f e = refl
  spin-res (suc n) f {t} e = cong (delay ,_) (Derived.funext R λ _ → spin-res n f {t} e)

  spin-drop : ∀ n w t → apply (T.drop n) w refl (spin (suc n) w t) ≡ spin n w t
  spin-drop zero w t = refl
  spin-drop (suc n) w t = cong (delay ,_) (Derived.funext R λ _ → spin-drop n w t)

  side : Cof Bool
  side = diagonal (var false) (var true)

  open-box : ∀ n → Tube (Stage n A) (end false) side
  cap (box (open-box n) w) = spin n w (end false)
  wall (box (open-box n) w) t _ = spin n w t
  attach (box (open-box n) w) _ = refl
  agree (box (open-box n) w) _ _ _ = refl
  base-res (open-box n) f = spin-res n f {end false} refl
  wall-res (open-box n) f {t} e _ _ = spin-res n f {t} e

  consecutive : ∀ n → Matches (T.drop n) (open-box (suc n)) (open-box n)
  caps (consecutive n) w = spin-drop n w (end false)
  walls (consecutive n) w {t} refl _ _ = spin-drop n w t

  module Infinite = T.Limit K (λ _ → prev-law) open-box consecutive

  -- The two names are unrelated in the generic world. Identifying them
  -- activates the diagonal wall on every observation of the same cone.
  inactive : ¬ Side side generic
  inactive ()

  merged : World Bool
  merged = pull (λ _ → var tt) generic

  active : ∀ n t → T.Cone.observe (Infinite.solution merged t) n ≡ spin n merged t
  active n t = Infinite.wall-law merged t refl n

  recomputed : ∀ n t →
    fill (D.again n (Pull.tube (λ _ → var tt) (open-box n))) generic t ≡ spin n merged t
  recomputed n t = trans (sym (D.substitute n (open-box n) generic t)) (active n t)

  -- For this payload even equality of the packaged cone is available.
  -- Use the two constructors, without global proof irrelevance.
  private
    normalize : ∀ {a b : Bool} → a ≡ b → a ≡ b
    normalize {false} {false} p = refl
    normalize {true} {true} p = refl

    recover : ∀ {a b : Bool} (p : a ≡ b) → normalize p ≡ p
    recover {false} refl = refl
    recover {true} refl = refl

    bits-set : IsSet Bool
    bits-set {false} {false} p q = trans (sym (recover p)) (recover q)
    bits-set {true} {true} p q = trans (sym (recover p)) (recover q)

    square : Square {X = Bool} previous
    square f e b = refl

  module C = Limit.Limit R protocol commands {A = A} (λ _ → previous) (λ _ → square)
  module Total = C.Sets (λ _ _ _ → bits-set) K (λ _ → prev-law)

  -- An arbitrary cone tube with a wall enabled by identifying the
  -- two free dimensions. This conclusion includes the truncation field.
  full-wall : ∀ {r} (b : Tube C.all r side) t →
              fill (Total.kan b) merged t ≡ wall (box b merged) t refl
  full-wall b t = on-wall (Total.kan b) merged t refl
