{-# OPTIONS --safe --without-K #-}

-- The earlier changing example inside the single universe. Coerce
-- an actual closure, then call it at an input with no predecessor.
-- Its true branch returns a small type. Its false branch runs
-- forever and has a provably empty shared result type.
module Cartesian.ChangingProgram where

open import Foundation
open import Cartesian.Changing using (A; B; Result; base-at; start₀-at; bind; module Example)
open import Cartesian.Uniform hiding (pull)
open import Cartesian.Faces using (end)
open import Cartesian.Pointed hiding (El; point)
open import Cartesian.ProbeLines using (one; equal)
open import Cartesian.PointedKan using (module Cubes)
open import Cartesian.ProbeTypes using (module Model)
open import Cartesian.Context using (travel; point)
open import Cartesian.Axis using (module Display)
open import Cartesian.BindAxis using (module Bind)
open import Cartesian.FrozenProbe using (module Represent)
open import Cartesian.Dependent using (Fib)
open import Cartesian.Container using (IsSet)
open import Cartesian.Leaves using (module Control)
open import Cartesian.ProgramKan using (module Theorem)
open import Cartesian.Traces using (module Trees)
open import Cartesian.Guarded using () renaming (module Model to Heads)
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules)

module For (R : Rules) where
  eq = equal one
  open Display R eq using (Place; read)
  module Old = Example R using (root; next; L; start₀; new; flat; restrict; no-origin; merge; distinct; module Runtime)

  I : Type (Place ⊥) (lsuc lzero)
  I = fst A , λ p x → reset (snd A (Bind.eval R eq bind p) x) (false , base-at (snd p) , ⊤)
  D : Family I (lsuc lzero)
  D = fst B , λ p x a z → reset (snd B (Bind.eval R eq bind p) x a z)
    (start₀-at _ , base-at (snd p) , λ _ → ⊤)

  module K = Cubes.For R eq I using (line)
  agrees : K.line ≡ Old.L
  agrees = refl
  open Old public using (next; start₀; new; flat; no-origin; merge; distinct)

  module Run (S : Signature) (s : IsSet (Command S)) where
    module C = Cubes.Program R eq I D S s using (F; line; coe; call; returns; code; decode; module Fill)
    module U = Cubes.For R eq C.F using (move-at)
    module Check = Old.Runtime S s using (module Active; no-force; higher; missing)
    open Control R S s using (TreeOf; module Delay)
    open Theorem R S s using (returned)
    open Heads R S s using (done)
    open Trees R S s using (module T; module Silent)

    -- Both the arrow and the dependent application are exactly
    -- the previous ones, now with the extra classifier structure.
    same-arrow : C.line ≡ Check.Active.functions
    same-arrow = refl
    same-result : ∀ x → Fib C.returns next start₀ x ≡ Fib Check.Active.returns next start₀ x
    same-result x = refl

    private
      run : (x : fst I) → TreeOf (Result (fst x))
      run (true , X) = returned , λ _ → X
      run (false , X) = Delay.tree , λ l → abort (Delay.empty l)
      seed : ∀ t → El C.line next t
      seed t = run , λ ρ → Cartesian.Pointed.point C.F (read next t ρ) run

    up = end {X = Names next} true
    transported : El C.line next start₀
    transported = travel C.coe (point next up (seed up)) start₀
    actual : transported ≡ seed start₀
    actual = Represent.Steps.computes R eq (forget C.F) U.move-at next up start₀ (seed up)

    -- The first observation includes the local payload for every
    -- probe of the newly introduced argument.
    returns : T.observe (C.call next start₀ transported new) 1 ≡
      (done , λ _ → Bool , λ ρ → start₀-at (fst (snd new ρ)) , tt , λ _ → ⊤)
    returns = cong (λ g → T.observe (C.call next start₀ g new) 1) actual

    quiet : C.call next start₀ transported Check.missing ≡ Silent.z (Fib C.returns next start₀ Check.missing)
    quiet = trans (cong (λ g → C.call next start₀ g Check.missing) actual)
      (Delay.write (Fib C.returns next start₀ Check.missing)
        (λ l → abort (Delay.empty l) , λ ρ → snd (seed start₀) ρ (fst Check.missing) (snd Check.missing ρ) l))
