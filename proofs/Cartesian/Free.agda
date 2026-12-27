{-# OPTIONS --safe --without-K #-}

-- Free diagrams. The indexing graph itself may be space-valued.
-- Transitions need neither inverses nor a bound on the length of a run.
module Cartesian.Free where

open import Foundation
open import Cartesian.Descent using (Graph)
open import Cartesian.Strings using (Base)
open import PathRules using (Rules; module Derived)
open import Cartesian.Uniform using (World; _⇒_; chain; keep; use; module FreshName)
  renaming (move to rename)
open import Cartesian.Faces using (var)
open import Cartesian.Directed using (Chart; Diagram; Val; send; unchanged; twice)

module Paths {a} (G : Graph a) where
  open Graph G public
  private
    variable
      i j k : Level
      Θ : Set k
      c d e v : Vertex

  infixr 6 _▹_
  infixr 5 _∙_

  data Walk (c : Vertex) : Vertex → Set a where
    stop : Walk c c
    _▹_ : Edge c d → Walk d e → Walk c e

  _∙_ : Walk c d → Walk d e → Walk c e
  stop ∙ q = q
  (f ▹ p) ∙ q = f ▹ (p ∙ q)

  done : (p : Walk c d) → p ∙ stop ≡ p
  done stop = refl
  done (f ▹ p) = cong (f ▹_) (done p)

  joined : (p : Walk c d) (q : Walk d e) (r : Walk e v) → (p ∙ q) ∙ r ≡ p ∙ q ∙ r
  joined stop q r = refl
  joined (f ▹ p) q r = cong (f ▹_) (joined p q r)

  category : Base a a
  Base.Point category = Vertex
  Base.Hom category = Walk
  Base.unit category _ = stop
  Base._∙_ category = _∙_
  Base.left category p = refl
  Base.right category = done
  Base.assoc category = joined

  record Action (i : Level) : Set (a ⊔ lsuc i) where
    field
      F : Vertex → Set i
      move : ∀ {c d} → Edge c d → F c → F d

    run : ∀ {c d} → Walk c d → F c → F d
    run stop x = x
    run (f ▹ p) x = run p (move f x)

    sequential : ∀ {c d e} (p : Walk c d) (q : Walk d e) x →
                 run q (run p x) ≡ run (p ∙ q) x
    sequential stop q x = refl
    sequential (f ▹ p) q x = sequential p q (move f x)

  open Action public

  record Over (A : Action i) (j : Level) : Set (a ⊔ i ⊔ lsuc j) where
    field
      B : ∀ c → F A c → Set j
      push : ∀ {c d} (f : Edge c d) x → B c x → B d (move A f x)

    convey : ∀ {c d} (p : Walk c d) x → B c x → B d (run A p x)
    convey stop x y = y
    convey (f ▹ p) x y = convey p (move A f x) (push f x y)
  open Over public

  diagram : (Θ → Action i) → Diagram category Θ i
  Val (diagram A) c θ = F (A θ) c
  send (diagram A) p θ = run (A θ) p
  unchanged (diagram A) c θ x = refl
  twice (diagram A) p q θ x = sequential (A θ) p q x

  -- No extra requirement on the action of fresh names is needed
  -- here. A walk with a right inverse must have length zero.
  private
    only : (p : Walk c d) (q r : Walk d c) → p ∙ q ≡ stop → p ∙ r ≡ stop → q ≡ r
    only stop q r h k = trans h (sym k)
    only (f ▹ p) q r () k

  chart : (R : Rules) {X : Set} (u : World X → Vertex)
          (v : ∀ {w w′} → w ⇒ w′ → Walk (u w) (u w′)) →
          (∀ w → v (keep w) ≡ stop) →
          (∀ {w w′ w″} (f : w ⇒ w′) (g : w′ ⇒ w″) → v (chain f g) ≡ v f ∙ v g) →
          Chart category X
  Chart.site (chart R u v h k) = u
  Chart.step (chart R u v h k) = v
  Chart.identity (chart R u v h k) = h
  Chart.compose (chart R u v h k) = k
  Chart.fresh-axis (chart R u v h k) w s t = only (v weaken) _ _ (split s) (split t)
    where
      open FreshName w
      split : ∀ r → v weaken ∙ v (use r) ≡ stop
      split r = trans (sym (k weaken (use r)))
        (trans (cong v (cong (rename var) (Derived.funext R (Use.same-base r)))) (h w))
