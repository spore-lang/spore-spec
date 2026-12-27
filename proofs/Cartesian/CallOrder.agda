{-# OPTIONS --safe --without-K #-}

-- Evaluation of the callee can itself be effectful. Sequence it
-- before the argument and the body, at their precise three grades.
module Cartesian.CallOrder where

open import Foundation
open import Purity.Lattice using (Purity; pure; runtime; _∨_)
open import Cartesian.Container using (IsSet)
open import Cartesian.Paired
import Cartesian.Pointed as T
import Cartesian.Graded as G
import Cartesian.ProtectedTerms as E
import Cartesian.Sequencing as Q
open import Cartesian.Traces using (module Trees)
open import Cartesian.OpenProducts using (module Scope; evaluate)
open import Cartesian.Higher using (encode)
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules; module Derived)

-- One extra stable variable. These are substitutions of the
-- paired context, including its potentially higher comparison.
module Extra {J h i} (Γ : Pair J h) (A : FamilyAt Γ i) where
  Δ = extend Γ A
  drop : Value (Π Δ (constant Δ Γ))
  drop = together (fst , λ _ _ → fst) (fst , λ _ _ → fst) (λ _ _ → fst)
  module W {j} (B : FamilyAt Γ j) = Change id Γ Δ drop B using (reindex; change; under)

  variable₀ : Section Δ (W.reindex A)
  variable₀ = section (snd , λ _ _ → snd) (snd , λ _ _ → snd) (λ _ _ → snd)

  insert : Section Γ A → Value (Π Γ (constant Γ Δ))
  first (insert a) = (λ z → z , fst (l a) z) , λ α z u → u , snd (l a) α z u
  second (insert a) = (λ z → z , fst (r a) z) , λ α z u → u , snd (r a) α z u
  holds (insert a) x y p = p , preserves a x y p

module For (M : Rules) (S : Signature) (s : IsSet (Command S)) where
  open G.For M S s using (Body; module Over; module Chain; module ChangeOf)
  open Derived M using (funext)
  open Trees M S s using (Program; module Map)
  open Q.For M S s using (bind) renaming (left to immediate)
  open E.Effect M S s using (module AtEnv) renaming (module Over to Steps)

  module Prefix {J h i j} (Γ : Pair J h) (A : FamilyAt Γ i) (B : FamilyAt Γ j) where
    open Extra Γ A using (Δ; insert; module W)
    module C = Over Δ (W.reindex B) using (raise)
    module F = Steps.Then (left Γ) (L A) (L B) using (seq; module K; module Run)
    module H = Steps.Then (right Γ) (R A) (R B) using (seq; module K)

    After : Purity → Set (h ⊔ i ⊔ j)
    After q = Body q Δ (W.reindex B)

    apply : (q : Purity) → Section Γ A → After q → Body q Γ B
    apply q a = ChangeOf.Input.body id Δ Γ (insert a) (W.reindex B) q

    run : (p q : Purity) → Body p Γ A → After q → Body (p ∨ q) Γ B
    run pure = apply
    run runtime q a b = section (F.seq (l a) (encode F.K.abstraction (l k)))
      (H.seq (r a) (encode H.K.abstraction (r k))) (λ _ _ _ → T.star)
      where k = C.raise q b

    module Execution (γ : T.El (left Γ)) where
      module X = AtEnv (left Γ) (L A) γ using (run; Result; unit-law)
      module Y = AtEnv (left Γ) (L B) γ using (run)
      enter = Scope.pair (left Γ) (L A) γ
      module Z x = AtEnv (left Δ) (L (W.reindex B)) (enter x) using (run)
      module In = Over Γ A using (raise)
      module Out = Over Γ B using (raise)
      first-step : ∀ q a b → Y.run (l (Out.raise q (apply q a b))) ≡
        Z.run (evaluate (left Γ) (L A) (l a) γ) (l (C.raise q b))
      first-step pure a b = refl
      first-step runtime a b = refl

      computes : ∀ p q a b → Y.run (l (Out.raise (p ∨ q) (run p q a b))) ≡
        bind (X.run (l (In.raise p a))) (λ x → Z.run x (l (C.raise q b)))
      computes pure q a b = trans (first-step q a b)
        (sym (trans (cong (λ t → bind t k) (X.unit-law (l a))) (immediate _ k)))
        where k = λ x → Z.run x (l (C.raise q b))
      computes runtime q a b = F.Run.sequences γ (l a) (encode F.K.abstraction (l (C.raise q b)))

  -- p grades the callee expression, q the argument expression,
  -- t the body of the function it produces.
  module Call {J h i j} (Γ : Pair J h) (A : FamilyAt Γ i) (B : FamilyAt (extend Γ A) j) where
    open Over.With Γ A B using (Arrow)
    module Saved = Chain Γ A B using (result; module Done)
    open Saved using (result)
    module X = Over Γ A using (raise)
    module Y t = Over Γ (Arrow t) using (raise)
    module Output = Steps.Dependent (left Γ) (L A) (L B) using (module Run; module Pure)

    module Callee (t : Purity) where
      F = Arrow t
      open Extra Γ F using (Δ; drop; variable₀; module W)
      module Start = Prefix Γ F result using (run; module Execution)
      A′ = W.reindex A
      B′ = Change.reindex id (extend Γ A) (extend Δ A′) (W.under A) B
      module Next = Chain Δ A′ B′ using (sequence; module AtEnv)
      module After = Over.With Δ A′ B′ using (Arrow)
      given : ∀ u → Section Δ (W.reindex (Arrow u)) → Section Δ (After.Arrow u)
      given pure f = f
      given runtime f = f
      arg : ∀ q → Body q Γ A → Body q Δ A′
      arg = ChangeOf.Input.body id Γ Δ drop A

      apply : ∀ p q → Body p Γ F → Body q Γ A → Body (p ∨ q ∨ t) Γ result
      apply p q f a = Start.run p (q ∨ t) f
        (Next.sequence q t (arg q a) (given t variable₀))

    call : ∀ p q t → Body p Γ (Arrow t) → Body q Γ A → Body (p ∨ q ∨ t) Γ result
    call p q t = Callee.apply t p q

    module Execution (γ : T.El (left Γ)) where
      module Input = AtEnv (left Γ) (L A) γ using (Result; run)
      module OutputAt = AtEnv (left Γ) (L result) γ using (Result; run)
      module Function t = AtEnv (left Γ) (L (Arrow t)) γ using (Result; run)
      module Save = Output.Run γ using (R; join; module Function)
      Dom = T.specialize (left Γ) (L A) γ
      Cod = Output.Pure.at-env γ

      invoke : ∀ t → Function.Result t → (x : Input.Result) → Program (Save.R x)
      invoke pure f = Save.Function.F.call (E.Effect.promote M S s Dom Cod f)
      invoke runtime f = Save.Function.F.call f

      module After (t q : Purity) (a : Body q Γ A) where
        open Callee t using (F; given; arg; module Next; module Start)
        open Extra Γ F using (Δ; drop; variable₀; module W)
        module Ch = Over Δ (W.reindex result) using (raise)
        module Step = Start.Execution γ using (enter; module Z)
        go : Function.Result t → Program OutputAt.Result
        go f = bind (Input.run (l (X.raise q a))) λ x →
          Map.lift (Save.join x) (invoke t f x)

        step : Function.Result t → Program OutputAt.Result
        step f = Step.Z.run f (l (Ch.raise (q ∨ t)
          (Next.sequence q t (arg q a) (given t variable₀))))
        by-body = λ f → Next.AtEnv.computes (Step.enter f) q t (arg q a) (given t variable₀)

      after : ∀ t q a f → After.step t q a f ≡ After.go t q a f
      after pure pure = After.by-body pure pure
      after pure runtime = After.by-body pure runtime
      after runtime pure = After.by-body runtime pure
      after runtime runtime = After.by-body runtime runtime

      computes : ∀ p q t f a → OutputAt.run (l (Saved.Done.raise (p ∨ q ∨ t) (call p q t f a))) ≡
        bind (Function.run t (l (Y.raise t p f))) (After.go t q a)
      computes p q t f a = trans (Callee.Start.Execution.computes t γ p (q ∨ t) f _)
        (cong (bind (Function.run t (l (Y.raise t p f)))) (funext (after t q a)))

  module Reindex {J K h k i j} (δ : K → J) (Γ : Pair J h) (Δ : Pair K k)
      (σ : Value (Π Δ (constant Δ (pull δ Γ))))
      (A : FamilyAt Γ i) (B : FamilyAt (extend Γ A) j) where
    module C = ChangeOf δ Γ Δ σ using (module Input; module With)
    module Old = Call Γ A B using (call)
    open C.With A B using (D′; function)
    module New = Call Δ (C.Input.reindex A) D′ using (call)
    result = Chain.result Γ A B
    substitute : ∀ p q t f a → C.Input.body result (p ∨ q ∨ t) (Old.call p q t f a) ≡
      New.call p q t (function p t f) (C.Input.body A q a)
    substitute pure pure pure f a = refl
    substitute pure pure runtime f a = refl
    substitute pure runtime pure f a = refl
    substitute pure runtime runtime f a = refl
    substitute runtime pure pure f a = refl
    substitute runtime pure runtime f a = refl
    substitute runtime runtime pure f a = refl
    substitute runtime runtime runtime f a = refl
