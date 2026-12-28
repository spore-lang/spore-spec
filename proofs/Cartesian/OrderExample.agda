{-# OPTIONS --safe --without-K #-}

-- If selection and argument evaluation are swapped, or the
-- argument is evaluated twice, the visible requests change.
module Cartesian.OrderExample where

open import Foundation
open import Cartesian.Paired
open import Cartesian.Isolation using (discrete)
import Cartesian.Pointed as P
import Cartesian.ProtectedTerms as Terms
import Cartesian.Graded as Grades
import Cartesian.CallOrder as Calls
import Cartesian.Sequencing as Seq
open import Cartesian.Container using (IsSet; pair-set)
open import Cartesian.Bits using (bits-set)
open import Cartesian.Traces using (module Trees)
open import Task.Tree using (Signature; signature; Command; Reply)
open import Purity.Lattice using (runtime)
open import PathRules using (Rules; module Derived)

Op = Bool × Bool
choose fetch : Op
choose = false , false
fetch = false , true
log : Bool → Op
log x = true , x

Answer : Op → Set
Answer (false , _) = Bool
Answer (true , _) = ⊤
S : Signature
S = signature Op Answer
s : IsSet (Command S)
s = pair-set bits-set λ _ → bits-set

-- The selected bit can be returned only at argument true.
Result : Bool → Set
Result false = ⊤
Result true = Bool
answer : Bool → (x : Bool) → Result x
answer b false = tt
answer b true = b

module Run (M : Rules) (J : Set) where
  open Derived M using (funext)
  open Seq.For M S s using (ask; now; bind)
  open Trees M S s using (Program; module T; module Map)
  open Grades.For M S s using (Body; module Over)
  open Terms.Effect M S s using (module Request)
  Γ = discrete ⊤ J
  A = constant Γ (discrete Bool J)
  ΓA = extend Γ A
  V : P.Family (left ΓA) lzero
  V = (Result ∘ snd) , λ _ _ _ _ → P.reset ⊤ tt
  B : FamilyAt ΓA lzero
  B = family V V (λ _ _ _ _ _ → ⊤)
  F = Over.With.Arrow Γ A B runtime

  γ : P.El (left Γ)
  γ = tt , λ _ → tt
  module BodyAt (b : Bool) = Request (left ΓA) V (log ∘ snd)
    (λ z _ → answer b (snd z)) (λ _ _ _ _ → tt) using (issue; value; issued)
  module Select = Request (left Γ) (L F) (λ _ → choose)
    (λ z b x → fst (BodyAt.issue b) (z , x))
    (λ _ _ _ _ _ _ _ → tt) using (issue; value; issued)
  module Read = Request (left Γ) (L A) (λ _ → fetch)
    (λ _ x → x) (λ _ _ _ _ → tt) using (issue; value; issued)

  callee : Body runtime Γ F
  callee = section Select.issue Select.issue (λ _ _ _ → P.star)
  argument : Body runtime Γ A
  argument = section Read.issue Read.issue (λ _ _ _ → P.star)

  module C = Calls.For.Call M S s Γ A B using (call; module Execution)
  module E = C.Execution γ using (module Input; module OutputAt; module Save;
                                  module Function; module After; invoke; computes)
  result : Program E.OutputAt.Result
  result = E.OutputAt.run (l (C.call runtime runtime runtime callee argument))

  invoke : ∀ b x → E.invoke runtime (Select.value γ b) (Read.value γ x) ≡
    ask (log x) (λ _ → now (answer b x , λ _ → tt))
  invoke b x = BodyAt.issued b ((tt , x) , λ _ → tt , tt)

  private
    -- Bind consumes a returned reply exactly once.
    step : ∀ {X : Set} c (u : Reply S c → X) (z : Program X) →
      z ≡ ask c (now ∘ u) → (k : X → Program E.OutputAt.Result) →
      bind z k ≡ ask c (k ∘ u)
    step c u ._ refl k = trans (Seq.For.requested M S s c (now ∘ u) k)
      (cong (ask c) (funext λ r → Seq.For.left M S s (u r) k))

    saved : Bool → Bool → E.OutputAt.Result
    saved b x = (x , answer b x) , λ _ → tt , tt
    finish : ∀ b x → Map.lift (E.Save.join (Read.value γ x))
      (E.invoke runtime (Select.value γ b) (Read.value γ x)) ≡
      ask (log x) (λ _ → now (saved b x))
    finish b x = trans (cong (Map.lift (E.Save.join (Read.value γ x))) (invoke b x))
      (T.Equality.ext E.OutputAt.Result λ { zero → refl ; (suc zero) → refl ; (suc (suc n)) → refl })

    rest = E.After.go runtime runtime argument
    second-step : ∀ b → rest (Select.value γ b) ≡
      ask fetch (λ x → ask (log x) (λ _ → now (saved b x)))
    second-step b = trans (step fetch (Read.value γ) _ (Read.issued γ)
      (λ x → Map.lift (E.Save.join x) (E.invoke runtime (Select.value γ b) x)))
      (cong (ask fetch) (funext (finish b)))

  -- Equality of full programs for all replies, including the
  -- stable dependent pair retained under protection.
  order : result ≡ ask choose (λ b → ask fetch (λ x →
    ask (log x) (λ _ → now ((x , answer b x) , λ _ → tt , tt))))
  order = trans (E.computes runtime runtime runtime callee argument)
    (trans (step choose (Select.value γ) _ (Select.issued γ) rest)
      (cong (ask choose) (funext second-step)))
