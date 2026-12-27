{-# OPTIONS --safe --without-K --two-level #-}

-- Use the same syntax for both sides of the isolation test.
module Cartesian.ObserverExamples where

open import Foundation hiding (cast)
open import Purity.Lattice using (pure; runtime; pure-bot)
open import Cartesian.ObserverSyntax using (strict; line; module Language)
open import Cartesian.Paired using (l; left; L; at) renaming (first to lhs)
open import Cartesian.Container using (IsSet)
open import Cartesian.Guarded using (module Model)
open import Cartesian.Traces using (module Trees)
import Cartesian.CallOrder as Calls
import Cartesian.PointedEquiv
import Cartesian.PointedEquality as Equality
import Cartesian.Sequencing as Seq
import Cartesian.ProtectedTerms as E
import Cartesian.Observers as O
import Cartesian.ObserverModel as Sem
open import Task.Tree using (Signature; Command; Reply)
open import Cartesian.PointedGlue using (Univalence)
open import PathRules using (Rules; module Derived)
open import Cartesian.Grafting using (module Build)

module For (M : Rules) (S : Signature) (s : IsSet (Command S)) (J V : Set) (univ : ∀ {i} → Univalence i) where
  open Language S
  open Sem.For M S s J V univ using (Env; ty; term)
  open O.For M S s J V univ using (empty; module Boolean)
  open Model M S s using (done)
  open Trees M S s using (module T; module Map; Program)
  open Seq.For M S s using (now; bind; requested) renaming (ask to send; left to left-unit)
  open Derived M using () renaming (funext to ext)
  open Build M S s using (immediate)
  C : Ty ε lzero
  C = Arr runtime (atom ⊤) (atom Bool)

  -- Lift an ordinary lambda and pass it to the observer.
  give : Bool → Tm ε pure C
  give b = widen pure-bot (lam (literal b))
  actual : ∀ b → lhs (at (Env ε) (ty C) (term (give b)) empty) ≡ Boolean.now b
  actual b = refl

  -- In a pure term the variable can be mentioned, stored, used
  -- as an endpoint, and passed through a universe.
  Δ₀ = ε ▻ C
  captured : Tm Δ₀ pure (C [ drop ])
  captured = top
  saved : Tm Δ₀ pure (El (code (C [ drop ])))
  saved = cast (inverse decode) captured

  check : Tm Δ₀ pure (atom Bool)
  check = cast atom-sub
    (transport (atom Bool) (convert (same line saved) strict) (cast (inverse atom-sub) (literal true)))
  constant : ∀ b → Boolean.run (lam check) (Boolean.now b) ≡ true
  constant b = refl

  -- Actually applying that variable gives a runtime term. There
  -- is no cast back to pure, even if this call returns at depth 1.
  argument : Tm Δ₀ pure (atom ⊤ [ drop ])
  argument = cast (inverse atom-sub) (literal tt)
  apply : Tm Δ₀ runtime (atom Bool)
  apply = cast (then (sub-cong atom-sub (single argument)) atom-sub)
    (app (cast (arr-sub drop) captured) argument)

  module Execution = E.Effect.AtEnv M S s (left (Env Δ₀)) (L (ty {Γ = Δ₀} (atom Bool))) using (run)
  returned : ∀ b → T.observe (Execution.run ((tt , fst (Boolean.now b)) ,
    λ α → tt , snd (Boolean.now b) α) (l (term apply))) 1 ≡ (done , λ _ → b , λ _ → tt)
  returned b = Boolean.returns b

  -- A request can be answered once and the exact reply retained
  -- with an Id proof whose type refers to that reply.
  module Request (c : Command S) where
    A₀ : Ty ε lzero
    A₀ = atom (Reply S c)
    x : Tm (ε ▻ A₀) pure (atom (Reply S c))
    x = cast atom-sub top
    B₀ = Eq strict x x
    keep : Tm ε pure (Arr pure A₀ B₀)
    keep = lam (same strict x)
    result : Tm ε runtime (Sum A₀ B₀)
    result = call (widen {q = runtime} pure-bot keep) (ask c)

    module Call = Calls.For.Call M S s (Env ε) (ty A₀) (ty B₀) using (module Execution)
    module Run = Call.Execution (lhs empty) using (module Input; module OutputAt; module Save;
      module After; module Function; computes; invoke)
    module Read = E.Effect.Request M S s (left (Env ε)) (L (ty A₀)) (λ _ → c)
      (λ _ r → r) (λ _ _ _ _ → tt) using (value; issued)
    module Invoke = E.Effect.Over.Dependent.Run M S s (left (Env ε)) (L (ty A₀))
      (L (ty B₀)) (lhs empty) using (executes)

    expected : Reply S c → Run.OutputAt.Result
    expected r = (r , refl) , λ _ → tt , Equality.keep

    private
      f = widen {q = runtime} pure-bot keep
      a = ask {Γ = ε} c
      callee = lhs (at (Env ε) (ty (Arr runtime A₀ B₀)) (term f) empty)
      cont : Run.Input.Result → Program Run.OutputAt.Result
      cont z = Map.lift (Run.Save.join z) (Run.invoke runtime callee z)
      done-at : ∀ r → cont (Read.value (lhs empty) r) ≡ now (expected r)
      done-at r = trans (cong (Map.lift (Run.Save.join z)) (Invoke.executes (l (term keep)) z))
        (T.Equality.ext Run.OutputAt.Result λ { zero → refl ; (suc n) → refl })
        where z = Read.value (lhs empty) r

      answer : Run.After.go runtime runtime (term a) callee ≡ send c (now ∘ expected)
      answer = trans (cong (λ z → bind z cont) (Read.issued (lhs empty)))
        (trans (requested c (now ∘ Read.value (lhs empty)) cont)
          (cong (send c) (ext λ r → trans (left-unit (Read.value (lhs empty) r) cont) (done-at r))))

    once : Run.OutputAt.run (l (term result)) ≡ send c (now ∘ expected)
    once = trans (Run.computes pure runtime runtime (term f) (term a))
      (trans (cong (λ z → bind z (Run.After.go runtime runtime (term a))) (immediate callee))
        (trans (left-unit callee (Run.After.go runtime runtime (term a))) answer))

  -- Input is an ordinary path variable, not an oracle for an
  -- arbitrary Boolean function on runtime closures. Go both ways
  -- through the internal, expanded equivalence predicate.
  module RoundTrip where
    Bit : Ty ε lzero
    Bit = atom Bool
    Loop = Eq line (code Bit) (code Bit)
    Here = ε ▻ Loop
    A₁ : Ty Here lzero
    A₁ = Bit [ drop ]
    path : Tm Here pure (Eq line (code A₁) (code A₁))
    path = cast (codes-sub drop) top
    back = to-path {A = A₁} {B = A₁} (to-equiv path)
    test : Tm Here pure (atom Bool)
    test = cast atom-sub (coe back (cast (inverse atom-sub) (literal true)))
    run : Bool ≡ Bool → Bool
    run p = fst (l (term test)) (tt , p)

    computes : ∀ p → run p ≡ Foundation.cast p true
    computes p = trans (cong (λ q → subst (λ T → T) q true)
      (cong fst (snd (univ Bool Bool (Cartesian.PointedEquiv.path-to-equiv p)) (p , refl)))) (cast-bit p)
      where
        cast-bit : ∀ {X : Set} (q : Bool ≡ X) → subst (λ T → T) q true ≡ Foundation.cast q true
        cast-bit refl = refl
