{-# OPTIONS --safe --without-K #-}

-- S-visibility for the same machine used to compare branch results.
-- The client stays fixed through all calls, closures and retries.
open import Foundation
open import Data.Dickson using (Fin; first; more)
open import Inference.Program.Syntax

module Inference.Program.Transparency {m : ℕ} (D : Language.Program (Fin m)) where

open Language (Fin m)
open import Evidence.Decision using (nat?; miss≠hit)
open import Inference.Opacity using (Policy; Allows)
open import Inference.Program.Flow using (position)
open import Inference.Program.Machine D
open import Inference.Program.Conversion D using (module Equations)
open import Inference.Program.Execution D using (module Search)
import Inference.Unfolding as U

open BodyMap (Fin m) public

-- No restriction on what a definition does after lookup. In particular
-- a guarded body may demand further definitions at arbitrary depth.
module Include (δ ε : Bodies) (keep : δ ⊆ ε) where
  private
    module A = Dynamics δ
    module B = Dynamics ε
    module L = Equations δ
    module R = Equations ε

    instruction-step : ∀ {s} (a : Instruction s) {u} → A.advance a ≡ hit u → B.advance a ≡ hit u
    instruction-step (control _) p = p
    instruction-step (consult {f} _) p with δ f in e
    ... | hit t rewrite keep f e = p
    ... | miss = abort (miss≠hit p)

  steps : ∀ {s t} → s A.↝ t → s B.↝ t
  steps A.stop = B.stop
  steps (A.move {s} h p) = B.move (instruction-step (instruction s) h) (steps p)

  preserves : ∀ {s t} → L.Def.Converts (U.call s) (U.call t) → R.Def.Converts (U.call s) (U.call t)
  preserves p with L.meeting p
  ... | A.meet a b = R.via (B.meet (steps a) (steps b))

record Access : Set where
  constructor access
  field
    lookup : Bodies
    genuine : lookup ⊆ transparent
  module ToFull = Include lookup transparent genuine
  module Read = Search lookup
  module Conv = Equations lookup

unrestricted : Access
unrestricted = access transparent (λ _ e → e)

-- The replay table is total on exactly the projected declarations.
-- Extra natural-number slots in the shared opacity policy are unused.
private
  extend : ∀ {n} → (Fin n → ℕ × Bool) → ℕ → ℕ × Bool
  extend {zero} _ _ = 0 , false
  extend {suc n} rows zero = rows first
  extend {suc n} rows (suc i) = extend (rows ∘ more) i

  lookup-position : ∀ {n} (rows : Fin n → ℕ × Bool) i → extend rows (position i) ≡ rows i
  lookup-position rows first = refl
  lookup-position rows (more i) = lookup-position (rows ∘ more) i

policy : (Fin m → ℕ × Bool) → Policy
Policy.owner (policy rows) = fst ∘ extend rows
Policy.opened (policy rows) = snd ∘ extend rows

resolved : ∀ rows i → let p = policy rows in
  (Policy.owner p (position i) , Policy.opened p (position i)) ≡ rows i
resolved = lookup-position

module Client (p : Policy) (client : ℕ) where
  Allowed : Fin m → Set
  Allowed f = Allows p client (position f)

  allowed? : ∀ f → Dec (Allowed f)
  allowed? f with nat? (Policy.owner p (position f)) client | Policy.opened p (position f)
  ... | yes e | _ = yes (inl e)
  ... | no _ | true = yes (inr refl)
  ... | no h | false = no λ { (inl e) → h e ; (inr ()) }

  visible : Program → Bodies
  visible E f with allowed? f
  ... | yes _ = hit (body (E f))
  ... | no _ = miss

  admitted : ∀ {E f t} → visible E f ≡ hit t → Allowed f × (body (E f) ≡ t)
  admitted {E} {f} h with allowed? f
  ... | yes a with h
  ...   | refl = a , refl
  admitted {E} {f} () | no _

  publish : ∀ {E f} → Allowed f → visible E f ≡ hit (body (E f))
  publish {E} {f} a with allowed? f
  ... | yes _ = refl
  ... | no h = abort (h a)

  private
    genuine : visible D ⊆ transparent
    genuine f e = cong hit (snd (admitted {D} {f} e))

  boundary : Access
  boundary = access (visible D) genuine

  -- Changing even all inaccessible bodies at once preserves every
  -- licensed prefix and every conversion, in both directions.
  module Replace (E : Program) (same : ∀ f → Allowed f → body (D f) ≡ body (E f)) where
    forward : visible D ⊆ visible E
    forward f e with admitted {D} {f} e
    ... | a , h = trans (publish {E} {f} a) (cong hit (trans (sym (same f a)) h))

    backward : visible E ⊆ visible D
    backward f e with admitted {E} {f} e
    ... | a , h = trans (publish {D} {f} a) (cong hit (trans (same f a) h))

    module To = Include (visible D) (visible E) forward
    module From = Include (visible E) (visible D) backward
