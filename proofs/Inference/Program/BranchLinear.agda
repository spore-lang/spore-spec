{-# OPTIONS --safe --without-K #-}

-- A suspended one-call continuation is a direct block. Give an
-- inserted result a private let name for this translation. Placement
-- is still checked on the source before this administrative binding.
open import Foundation
open import Arithmetic.Natural using (bottom; rise)
open import Evidence.Decision using (hit; miss)
open import Inference.Program.Operands
open import Inference.Program.Branch
open import Inference.Program.BranchRun
import Inference.Program.BranchCheck as Check
import Inference.Program.Transfers as T

module Inference.Program.BranchLinear (s : Signature) where

module C = Check s direct
module S = T.Site s
private
  variable
    A L : Set
    us zs ps : List Expr
    t : Expr
    ℓ : Level
    X : Set ℓ

lines : List Expr → Expr → Code A
lines [] t = give t
lines (u ∷ us) t = define u (lines us t)

body : Continuation → Code A
body forward = give (saved 0)
body (continue _ us t) = lines us t

inputs-only : Change → Change
inputs-only preserve = preserve
inputs-only (provide m xs bs _) = supply m xs bs

block : List A → Change → Code A
block ts c = ask ts (inputs-only c) (body (pending c))

module AtResult (ps : List Expr) where
  module Q = T.Post s ps
  scope : List Expr → C.Scope
  scope zs = C.scope ((count s , weaken ps) ∷ []) zs [] (λ _ → miss)

  -- Both directions keep every let, including an unused one.
  embed : Q.Sequence zs us t → C.Checked (scope zs) (lines {A} us t)
  embed (Q.yield h) = h
  embed (Q.bind h p) = (_ , _ , h) , embed p

  recover : ∀ us → C.Checked (scope zs) (lines {A} us t) → Q.Sequence zs us t
  recover [] h = Q.yield h
  recover (_ ∷ us) ((_ , _ , h) , p) = Q.bind h (recover us p)

  completes : ∀ k → Q.Completes k → C.Checked (C.payload C.initial ps) (body {A} k)
  completes forward eq = subst (Typing.Derives s (operations s) (waiting (count s) ps) (saved 0) (count s))
    (cong weaken eq) (Typing.variable′ {s = s} {a = outer} (rise bottom))
  completes (continue _ _ _) (_ , h) = embed h

checked : ∀ (ts : List A) c → S.Checked c → C.Checked C.initial (block ts c)
checked {A} ts preserve (S.kept , h) = S.kept , (refl , refl) , AtResult.completes (result s) {A} forward h
checked ts (provide m xs bs k) (S.supplied a l p q , h) =
  S.supplied a l p q , (refl , refl) , AtResult.completes _ k h

module Execute {ℓ} {X : Set ℓ} (d : X) (xs : List X) (f : Algebra X) (α : Indices X) where
  private
    module E = Run d s direct
    module V = Eval d f
    a = xs , f , α

    ordinary : ∀ us t (h : Handlers L X (lines {A} us t)) ys →
      E.run (lines us t) h a (ys , []) ≡ (hit (V.run xs ys us t) , [])
    ordinary [] t h ys = refl
    ordinary (u ∷ us) t h ys = ordinary us t (λ i → h (after i)) (ys ++ (V.term (locals d xs ys) u ∷ []))

  continues : ∀ k (h : Handlers L X (body {A} k)) y →
    E.run (body k) h a (bind empty y) ≡ (hit (V.unwind k xs y) , [])
  continues forward h y = refl
  continues (continue _ us t) h y = ordinary us t h (y ∷ [])

  -- The surrounding block adds exactly the return event of this
  -- particular call to the child's log. No handler runs a second time.
  resumes : ∀ ts c (h : Handlers L X (block {A} ts c)) y →
    let u = shift d a (inputs-only c) in fst (h this u) ≡ hit y →
      E.run (block ts c) h a empty ≡
      push (snd (h this u) ++ (child (E.target u) (hit y) ∷ [])) (hit (V.unwind (pending c) xs y) , [])
  resumes ts c h y eq rewrite eq =
    cong (push _) (continues (pending c) (λ i → h (next i)) y)
