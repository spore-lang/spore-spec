{-# OPTIONS --safe --without-K #-}

-- A completed typed execution can be interrupted at any machine
-- state. A client reaches the same answer, or a precise request for
-- an unavailable definition. The remaining computation retains its
-- result, including higher-order results that have no data readback.
open import Foundation
open import Data.Dickson using (Fin)
open import Inference.Program.Syntax

module Inference.Program.Progress {m : ℕ} (D : Language.Program (Fin m)) where

open Language (Fin m)
open import Inference.Program.Machine D
open import Inference.Program.Transparency D using (Access; _⊆_; module Include)
open import Inference.Program.Relation D using (Rel; Produces; yield)
open import Inference.Program.Conversion D using (continue; module Def)
import Inference.Program.Substitution D as S
import Inference.Unfolding as U

private
  variable
    s t u w : State
    v x y : Value
    f : Fin m
    ρ : Env
    k : Stack
    j l : Job
    R : Rel

module Client (boundary : Access) where
  open Access boundary using (lookup; genuine)
  module Visible = Dynamics lookup

  -- Keeping the call shape makes it impossible to report an
  -- undecided guard, a neutral function or an empty row as a denial.
  data Denied : Fin m → State → Set where
    denied : CallHead f s ρ k → lookup f ≡ miss → Denied f s

  held : Denied f s → Visible.step s ≡ miss
  held (denied zero-lookup e) rewrite e = refl
  held (denied global-lookup e) rewrite e = refl

  -- Substitution may unblock a guard, but can never grant permission.
  persists : ∀ σ tail → Denied f s → Denied f (S.plug σ tail s)
  persists σ tail (denied zero-lookup e) = denied zero-lookup e
  persists σ tail (denied global-lookup e) = denied global-lookup e

  cannot-return : Denied f s → ¬ (s Visible.↝ (return v ▷ []))
  cannot-return h p with Visible.fixed (held h) p
  ... | refl with h
  ...   | denied () _

  data End (v : Value) : State → Set where
    answered : End v (return v ▷ [])
    withheld : Denied f s → End v s

  private
    halted : End v s → Visible.step s ≡ miss
    halted answered = refl
    halted (withheld h) = held h

    attempt : (i : Instruction s) → advance i ≡ hit t →
      (Visible.advance i ≡ hit t) ⊎ (Σ (Fin m) λ f → Denied f s)
    attempt (control _) e = inl e
    attempt (consult {f} c) e with lookup f in p
    ... | miss = inr (f , denied c p)
    ... | hit b with genuine f p
    ...   | refl = inl e

  record Cut (s : State) (v : Value) : Set where
    constructor cut-at
    field
      point : State
      prefix : s Visible.↝ point
      reason : End v point
      resume : point ↝ (return v ▷ [])

    stopped : Visible.step point ≡ miss
    stopped = halted reason

    unique-point : ∀ {u} → s Visible.↝ u → Visible.step u ≡ miss → point ≡ u
    unique-point p e = Visible.ends-equal stopped e (Visible.forks prefix p)

    -- The additional caller is arbitrary, not part of the substitution.
    later : ∀ σ k → (S.plug σ k s Visible.↝ S.plug σ k point) ×
      (S.plug σ k point ↝ (return (S.val σ v) ▷ k))
    later σ k = S.Changing.under σ lookup k prefix , S.under σ k resume

  cut : s ↝ (return v ▷ []) → Cut s v
  cut stop = cut-at _ Visible.stop answered stop
  cut (move {s} p r) with attempt (instruction s) p
  ... | inr (_ , h) = cut-at s Visible.stop (withheld h) (move p r)
  ... | inl h with cut r
  ...   | cut-at u q e z = cut-at u (Visible.move h q) e z

-- More visible definitions can extend an existing prefix without
-- repeating any work. Restarting from the current point or from the
-- source yields exactly the same state, not just the same final data.
module Extend (α β : Access) (allows : Access.lookup α ⊆ Access.lookup β) where
  private
    module A = Client α
    module B = Client β
    module Include′ = Include (Access.lookup α) (Access.lookup β) allows

  beyond : (a : A.Cut s v) (b : B.Cut s x) → A.Cut.point a B.Visible.↝ B.Cut.point b
  beyond a b = B.Visible.remaining (Include′.steps (A.Cut.prefix a)) (B.Cut.prefix b) (B.Cut.stopped b)

  -- No later substitution or caller can evade the first denial.
  -- A more transparent client that finishes must admit this body.
  required : (a : A.Cut s v) → A.Denied f (A.Cut.point a) → ∀ σ k →
    S.plug σ k s B.Visible.↝ (return x ▷ []) → Access.lookup β f ≡ hit (body (D f))
  required {f = f} a (A.denied site _) σ k r with Access.lookup β f in e
  ... | hit t with Access.genuine β f e
  ...   | refl = refl
  required {f = f} a (A.denied site _) σ k r | miss =
    abort (B.cannot-return (B.persists σ k (B.denied site e))
      (B.Visible.suffix (Include′.steps (fst (A.Cut.later a σ k))) r))

  resume-at : (a : A.Cut s v) (b : B.Cut s x) → (c : B.Cut (A.Cut.point a) y) →
    B.Cut.point c ≡ B.Cut.point b
  resume-at a b c = B.Cut.unique-point c (beyond a b) (B.Cut.stopped b)

  coherent : (a : A.Cut s v) (b : B.Cut s x) →
    B.Cut.point (B.cut (A.Cut.resume a)) ≡ B.Cut.point b
  coherent a b = resume-at a b (B.cut (A.Cut.resume a))

-- A state includes its stack. Its semantic result type therefore
-- describes the enclosing computation, not the current subexpression.
-- Both sides may pause at different calls and under different policies.
record Preserved (R : Rel) (s t : State) : Set where
  constructor related-at
  field
    lhs rhs : Value
    run-l : s ↝ (return lhs ▷ [])
    run-r : t ↝ (return rhs ▷ [])
    related : R lhs rhs

module Trace {R s t} (p : Preserved R s t) where
  open Preserved p

  results : s ↝ (return x ▷ []) → t ↝ (return y ▷ []) → R x y
  results p q with unique run-l p | unique run-r q
  ... | refl | refl = related

  convert : Def.Converts (U.call u) (U.call s) → Def.Converts (U.call w) (U.call t) →
    Preserved R u w
  convert p q = related-at lhs rhs (continue p run-l) (continue q run-r) related

  module During (α β : Access) where
    private
      module A = Client α
      module B = Client β

    prefix : s A.Visible.↝ u → t B.Visible.↝ w → Preserved R u w
    prefix p q = related-at lhs rhs
      (suffix (Access.ToFull.steps α p) run-l) (suffix (Access.ToFull.steps β q) run-r) related

    left-cut = A.cut run-l
    right-cut = B.cut run-r

    stopped : Preserved R (A.Cut.point left-cut) (B.Cut.point right-cut)
    stopped = prefix (A.Cut.prefix left-cut) (B.Cut.prefix right-cut)

produced : Produces R j l → Preserved R (j ▷ []) (l ▷ [])
produced (yield x y p q r) = related-at x y (complete p) (complete q) r
