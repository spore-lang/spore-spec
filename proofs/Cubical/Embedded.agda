{-# OPTIONS --safe --cubical #-}

-- Read the old twisted Bool box through the new model. Classifying
-- its relative edge must also flip the bit by actual type coercion.
module Cubical.Embedded where

open import Foundation
import Cartesian.Higher
open import Cartesian.Faces using (end)
open import Cartesian.Uniform using (generic; fill)
open import Cartesian.Pointed using (El; star)
open import Cartesian.ProbeLines using (one; equal)
open import Cartesian.Presentation using (put; get; at; tube)
import Cartesian.Embedding as E
import Cartesian.EmbeddedPath as Relative
open import Cubical.Kernel using (model; module Bridge)
open import Cubical.Singular using (Segment; left; right; line; ends; shrink;
  module FamiliesAt; module CartesianFlip; module Space)
open import Cubical.Erasure using (Empty)

module Model = E.For model (equal one) Segment ends (λ s → Bridge.path-to-id (shrink s))
  using (embed; code; shared; module AtPoint)
open CartesianFlip using (F; input; flipped; module L)
start stop : FamiliesAt.Context ⊥
start = Space.origin , left
stop = Space.origin , right
step : start ≡ stop
step = Bridge.path-to-id (λ i → Space.origin , line i)

module Twisted = Model.AtPoint F (Model.embed F) start using (rep; whole; recovers)
module Edge = Relative.For model (equal one) {⊥} F
  (Model.code (Model.embed F)) (Model.shared (Model.embed F))
  using (path; convert; left; right; follows; via-id; module C)
module Flat = Relative.For model (equal one) {⊥} (λ (_ : FamiliesAt.Context ⊥) → Bool)
  (λ _ → E.constant _ Bool) (λ _ → Cartesian.Higher.iso id id (λ _ → refl) (λ _ → refl))
  using (path; convert; follows)

old-box : at (put Twisted.rep) generic (end true)
  (fill (Twisted.whole (tube (get Twisted.rep) input)) generic (end true)) Space.origin ≡ false
old-box = trans (cong (λ g → g Space.origin) (Twisted.recovers input generic (end true))) flipped

bit : El (Edge.left start)
bit = true , λ _ → star

result : subst F step true ≡ false
result = trans (sym (L.along step true)) flipped

flips : fst (Edge.convert step bit) ≡ false
flips = trans (Edge.follows step bit) result
converted : fst (Edge.C.Along.via-id (Edge.left start) (Edge.right stop) (Edge.path step) bit) ≡ false
converted = trans (Edge.via-id step bit) result

stays : fst (Flat.convert step bit) ≡ true
stays = trans (Flat.follows step bit) (constant step)
  where
    constant : ∀ {a b : FamiliesAt.Context ⊥} (p : a ≡ b) → subst (λ _ → Bool) p true ≡ true
    constant refl = refl

different : Edge.path step ≡ Flat.path step → Empty
different p = absurd (trans (sym flips) (trans (cong {x = Edge.path step} {y = Flat.path step}
  (λ v → fst (Edge.C.coe (Edge.left start) (Edge.right stop) v bit)) p) stays))
  where
    absurd : false ≡ true → Empty
    absurd ()
