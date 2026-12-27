{-# OPTIONS --safe --without-K --two-level #-}

-- Homogeneous composition in an observing context. Choices of
-- walls are inputs to a run, with no relational hypothesis on
-- them. Each choice may depend on the preceding actual fills.
module Cartesian.ObserverComposition where

open import Foundation hiding (cast)
open import Agda.Primitive using (SSetω)
open import Purity.Lattice using (pure; runtime)
open import Cartesian.ObserverSyntax using (module Language)
open import Cartesian.Decision using (Decide; module Test)
open import Cartesian.Faces using (Dim; act-dim; Active; Cof)
open import Cartesian.PointedComposition using (module Operations)
open import Cartesian.OpenBox using (module Row)
open import Cartesian.Filling using (Composition)
open import Cartesian.Paired using (left; right; Value; L; R; l; r; holds; together; at; preserves)
  renaming (first to lhs; second to rhs)
open import Cartesian.PairedEquality using (join)
open import Cartesian.OpenProducts using (evaluate; module Scope)
open import Cartesian.Container using (IsSet)
open import Cartesian.PointedGlue using (Univalence)
import Cartesian.Pointed as P
import Cartesian.Observers as O
import Cartesian.ObserverModel as Sem
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules; module Derived)

module Fixed (M : Rules) {X V i} (eq : Decide V) (A : P.Type (X → Dim V) i)
             (a : P.El A) (start : Dim X) (φ : Cof X) where
  open Derived M using (funext)
  open Test eq using (active?)
  open Composition
  module Probe α = Row eq (λ _ → snd A α) using (at; module AtSource)
  module Part α = Probe.AtSource α (act-dim α start) (fst a) (snd a α)
    using (System; module System; boundary)
  module Op α = Operations.Fixed eq (snd A α (fst a)) using (hcom; free)
  module Source α = Operations.AtSource eq (λ _ → snd A α) (act-dim α start) (fst a) (snd a α)
    using (aligned)

  Walls : Set i
  Walls = ∀ α → Part.System α (Active φ α)

  constant : Walls
  Part.System.side (constant α) _ = ((fst a , λ _ → snd a α) , refl)
  Part.System.agree (constant α) _ _ = refl

  -- Align wall representatives along their attachments, then
  -- use the fixed-type operation, including its free action.
  result : Walls → Dim X → P.El A
  result w t = fst a , λ α →
    compose (Op.hcom α (active? φ α)) (Source.aligned α (w α)) (act-dim α t)
  initial : ∀ w → result w start ≡ a
  initial w = cong (fst a ,_) (funext λ α → same (Op.hcom α (active? φ α)) (Source.aligned α (w α)))
  boundary : ∀ w t α p →
    (fst a , snd (result w t) α) ≡ Probe.at α (act-dim α t) (fst (Part.System.side (w α) p))
  boundary w t α p = trans
    (cong (fst a ,_) (on-wall (Op.hcom α (active? φ α)) (Source.aligned α (w α)) (act-dim α t) p))
    (Part.boundary α (Part.System.side (w α) p) (act-dim α t))
  unconstrained : ∀ w t α → ¬ Active φ α → ¬ (act-dim α start ≡ act-dim α t) →
    snd (result w t) α ≡ P.homogeneous (snd A α (fst a)) (snd a α)
  unconstrained w t α = Op.free α (active? φ α) (Source.aligned α (w α)) (act-dim α t)

module LanguageAt (S : Signature) (X : Set) where
  open Language S
  data Program (Y : Set) : ∀ {g} → Ctx g → SSetω where
    finish : Tm Γ pure (atom Y) → Program Y Γ
    let-hcom : (A : Ty Γ i) → Tm Γ pure A → Dim X → Dim X → Cof X →
               Program Y (Γ ▻ A) → Program Y Γ

  -- A reference observation, not an equation on filled values.
  reference : ∀ {Y} → Program Y Γ → Tm Γ pure (atom Y)
  reference (finish k) = k
  reference (let-hcom A a _ _ _ k) = cast atom-sub (use (reference k) (single a))

data End : Setω where
  stop : End

record Choices {i} (A : Set i) (B : A → Setω) : Setω where
  constructor more
  field
    head : A
    rest : B head
open Choices

module For (M : Rules) (S : Signature) (s : IsSet (Command S))
    {X V : Set} (eq : Decide V) (u : ∀ {i} → Univalence i) where
  open Language S
  open LanguageAt S X
  J = X → Dim V
  open Sem.For M S s J V u using (Env; ty; term)

  module Stage {g i} {Γ : Ctx g} (A : Ty Γ i) (a : Tm Γ pure A) (start target : Dim X)
               (φ : Cof X) (γ : P.El (left (Env Γ))) where
    Carrier = P.specialize (left (Env Γ)) (L (ty A)) γ
    cap = evaluate (left (Env Γ)) (L (ty A)) (l (term a)) γ
    module Op = Fixed M eq Carrier cap start φ using (Walls; constant; result; module Part)
    next : Op.Walls → P.El (left (Env (Γ ▻ A)))
    next w = Scope.pair (left (Env Γ)) (L (ty A)) γ (Op.result w target)

  Inputs : ∀ {Y} → Program Y Γ → P.El (left (Env Γ)) → Setω
  Inputs (finish _) γ = End
  Inputs (let-hcom A a d e φ k) γ = Choices (Stage.Op.Walls A a d e φ γ)
    (λ w → Inputs k (Stage.next A a d e φ γ w))

  defaults : ∀ {Y} (k : Program Y Γ) γ → Inputs k γ
  defaults (finish _) γ = stop
  defaults (let-hcom A a d e φ k) γ = more w (defaults k (Stage.next A a d e φ γ w))
    where w = Stage.Op.constant A a d e φ γ

  run : ∀ {Y} (k : Program Y Γ) γ → Inputs k γ → Y
  run (finish a) γ _ = fst (l (term a)) (fst γ)
  run (let-hcom A a d e φ k) γ w = run k (Stage.next A a d e φ γ (head w)) (rest w)

  -- Only the left run is supplied with walls. At each step its
  -- actual output is paired with the cap on the right. The tail
  -- can use the filled value in its types as well as its terms.
  sound : ∀ {Y} (k : Program Y Γ) (γ : Value (Env Γ)) w →
    run k (lhs γ) w ≡ fst (r (term (reference k))) (fst (rhs γ))
  sound (finish a) γ w = preserves (term a) _ _ (holds γ)
  sound {Γ = Γ} (let-hcom A a d e φ k) γ w =
    sound k (join (Env Γ) (ty A) γ (together filled (rhs v) (holds v))) (rest w)
    where
      v = at (Env Γ) (ty A) (term a) γ
      filled = Stage.Op.result A a d e φ (lhs γ) (head w) e

  module Observe {g i j} {Γ : Ctx g} (A : Ty Γ i) (B : Ty (Γ ▻ A) j) (γ : Value (Env Γ)) where
    module F = O.For.AtInput M S s J V u A B γ using (Input; Output; C)
    Closure = Arr runtime A B
    Context = Γ ▻ Closure
    ctx : P.El (left F.C) → Value (Env Context)
    ctx a = join (Env Γ) (ty Closure) γ (together a silent (λ _ _ _ → P.star))
      where silent = P.Runtime.With.silent M S s (right F.Input) (R F.Output)

    independent : ∀ {Y} (k : Program Y Context) a b wa wb →
      run k (lhs (ctx a)) wa ≡ run k (lhs (ctx b)) wb
    independent k a b wa wb = trans (sound k (ctx a) wa) (sym (sound k (ctx b) wb))
