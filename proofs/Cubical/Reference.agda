{-# OPTIONS --safe --cubical #-}

-- This entry uses Agda's De Morgan operations. The representation and
-- transport laws in Purity.Reference use only the abstract path rules.
module Cubical.Reference where

open import Cubical.Identity
open import Cubical.Kernel using (model; module Bridge)
open import Cubical.Glue using (to-path; negation) renaming (flip to negate)
open import Cubical.Erasure using (Empty; no-path)
open import Cubical.Views using (concat; reverse)
open import Agda.Primitive.Cubical using (itIsOne)
open import Agda.Builtin.Cubical.Sub using (Sub) renaming (primSubOut to out)
open import Foundation using (Bool; false; true; List; []; _∷_; Σ; _,_; fst; snd)
open import Purity.Reference using (module Store)

-- The world stays fixed while the type presented by the handle varies.
-- A path of addresses is recovered at *every* intermediate coordinate.
module Filling {i} {Ty : Set i} (El : Ty → Set i) (Δ : List Ty) (A : I → Set i) where
  open Store Ty El
  open Views.AtWorld model Δ

  module Box (φ : I) (wall : (r : I) → Partial φ (Handle (A r)))
             (cap : Sub (Handle (A i0)) φ (wall i0)) where
    fill : (r : I) → Handle (A r)
    fill r = primComp (λ s → Handle (A (r ∧ s))) (λ s → λ where
        (φ = i1) → wall (r ∧ s) itIsOne
        (r = i0) → out cap) (out cap)

    origin : Id (fill i0) (out cap)
    origin = refl

    address : ∀ r → Path (fst (fill r)) (fst (out cap))
    address r j = fst (fill (r ∧ (~ j)))

    read-line : ∀ h → Path (read (fill i1) h) (path-transport (λ X → X) (λ r → A r) (read (out cap) h))
    read-line h j = primTransp (λ k → A ((~ j) ∨ k)) (~ j) (read (fill (~ j)) h)

    write-line : ∀ x h → Path (write (fill i1) (path-transport (λ X → X) (λ r → A r) x) h)
                              (write (out cap) x h)
    write-line x h j = write (fill (~ j)) (primTransp (λ k → A ((~ j) ∧ k)) j x) h

  side : (wall : (r : I) → Partial i1 (Handle (A r))) (cap : Sub (Handle (A i0)) i1 (wall i0))
         (r : I) → Id (Box.fill i1 wall cap r) (wall r itIsOne)
  side wall cap r = refl

-- The second cell stores a state transition. Running it is separate
-- from transporting the handle. The state component is the first cell.
Action : Set → Set
Action X = Bool → Σ Bool (λ _ → X)

Cell : Bool → Set
Cell false = Bool
Cell true = Action Bool

open Store Bool Cell
open Views model
Γ = true ∷ false ∷ []
open AtWorld Γ

flag : Handle Bool
flag = expose (older newest)

action : Handle (Action Bool)
action = expose newest

start : Heap Γ
start = new (λ x → negate x , x) (new true empty)

original : Id (read flag start) true
original = refl

flip : Path Bool Bool
flip = to-path negation

other : Handle Bool
other = move flip flag

-- Computation tests use the ordinary heterogeneous heap and its get/set.
-- No custom conversions are supplied to the transported handle.
inspect : Path (read other start) false
inspect = read-move flip flag start

changed : Heap Γ
changed = write other true start

visible : Path (read flag changed) false
visible = map (read flag) (write-move flip flag false start)

round-trip : Path (read other changed) true
round-trip = read-write other true start

through-id : Path (read (via-id (Bridge.path-to-id flip) flag) start) false
through-id = concat (map (λ r → read r start) (agrees flip flag)) inspect

cannot-erase : Path other flag → Empty
cannot-erase p = no-path (concat (map (λ r → read r start) (reverse p)) inspect)

-- These closed cases also reduce, independently of the general laws.
read-reduces : Id (read other start) false
read-reduces = refl

write-reduces : Id (read flag changed) false
write-reduces = refl

-- Change just the answer of the stored transition. Both calls write
-- the same new state, but they return different values to the caller.
adapted : Handle (Action Bool)
adapted = move (map Action flip) action

run : Handle (Action Bool) → Heap Γ → Σ (Heap Γ) (λ _ → Bool)
run r h = let step = read r h (read flag h) in write flag (fst step) h , snd step

original-result : Id (snd (run action start)) true
original-result = refl

adapted-result : Id (snd (run adapted start)) false
adapted-result = refl

same-effect : Id (fst (run adapted start)) (fst (run action start))
same-effect = refl

state-changed : Id (read flag (fst (run adapted start))) false
state-changed = refl
