{-# OPTIONS --safe --without-K #-}

-- Rows are caller parameters, columns are callee parameters. Keep the
-- complete observed matrix. Every claimed link has to come from the
-- variable, let, projection or application that supplied that argument.
module Inference.Program.Flow where

open import Foundation
open import Inference.Program.Syntax
open import Inference.Program.Patterns using (Origin; free; input-at; under-input; from-fields)
open import Data.WellFounded using (WF)
open import Data.Dickson using (Fin; first; more)
open import Data.Structural public using (Transitive)
open import Data.Matrix public using (Row; Matrix) renaming (nil to end-row; cons to cell)
open import Evidence.Decision using (nat?)
import Data.Matrix as M
import Data.Decision as C
import Data.CheckClosure as CC
import Data.Structural as S
import Data.Saturation as Sat

private
  variable
    m n : ℕ

record Table (m : ℕ) : Set where
  constructor graph
  field
    width : ℕ
    direct : CC.Table m width

position : Fin n → ℕ
position first = 0
position (more i) = suc (position i)

source : List Origin → ℕ → Origin
source [] _ = free
source (x ∷ xs) zero = x
source (x ∷ xs) (suc j) = source xs j

Claim : Grade → ℕ → Origin → Set
Claim unknown _ _ = ⊤
Claim weak i x = x ≡ input-at i
Claim strong i x = x ≡ under-input i

private
  claim? : ∀ g i x → Dec (Claim g i x)
  claim? unknown _ _ = yes tt
  claim? weak _ free = no λ ()
  claim? weak _ (from-fields _ _) = no λ ()
  claim? weak _ (under-input _) = no λ ()
  claim? weak i (input-at j) with nat? i j
  ... | yes refl = yes refl
  ... | no p = no λ { refl → p refl }
  claim? strong _ free = no λ ()
  claim? strong _ (from-fields _ _) = no λ ()
  claim? strong _ (input-at _) = no λ ()
  claim? strong i (under-input j) with nat? i j
  ... | yes refl = yes refl
  ... | no p = no λ { refl → p refl }

Supports : List Origin → Matrix n → Set
Supports gs A = ∀ i j → Claim (M.entry A i j) (position i) (source gs (position j))

module Edges {m} (t : Table m) where
  open Table t

  Witnessed : (Matrix width → Set) → List (Matrix width) → Set
  Witnessed P ms = Σ (Matrix width) λ A → At A ms × P A

  find : ∀ {P} → (∀ A → Dec (P A)) → ∀ ms → Choice (Witnessed P ms)
  find decide [] = miss
  find decide (a ∷ ms) with decide a
  ... | yes h = hit (a , here , h)
  ... | no _ with find decide ms
  ...   | hit (b , p , h) = hit (b , there p , h)
  ...   | miss = miss

  Edge : Fin m → Fin m → List Origin → Set
  Edge f h gs = Witnessed (Supports gs) (direct f h)

  license : ∀ f h gs → Choice (Edge f h gs)
  license f h gs = find (λ A → C.every λ i → C.every λ j →
    claim? (M.entry A i j) (position i) (source gs (position j))) (direct f h)

  Flat : Matrix width → Set
  Flat A = ∀ i j → ¬ (M.entry A i j ≡ strong)

  stationary : ∀ f → Choice (Witnessed Flat (direct f f))
  stationary f = find (λ A → C.every λ i → C.every λ j → flat? (M.entry A i j)) (direct f f)
    where
    flat? : ∀ g → Dec (¬ (g ≡ strong))
    flat? unknown = yes λ ()
    flat? weak = yes λ ()
    flat? strong = no λ p → p refl

module Order {X : Set} (R : X → X → Set) (join : Transitive R)
             {m : ℕ} (t : Table m) where
  open Table t
  open S.Measure.Width R join width

  Point = Fin m × (ℕ → X)

  Call : Point → Point → Set
  Call (h , y) (f , x) = Σ (Matrix width) λ A → At A (direct f h) ×
    Link A (y ∘ position) (x ∘ position)

  terminate : Choice (WF Call)
  terminate with Sat.decide direct
  ... | yes (table , sub , ok) = hit (Data.WellFounded.Measure.sound {R = Call} {S = G.Path}
    (λ { (f , x) → f , x ∘ position })
    (λ { {h , y} {f , x} (A , p , q) → A , sub f h p , q })
    (G.well-founded (Sat.names m) Sat.listed))
    where
    module G = Sound (CC.Verify.certificate table ok)
  ... | no _ = miss
