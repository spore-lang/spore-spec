{-# OPTIONS --safe --without-K --two-level #-}

-- Interpret every derivation twice, producing the comparison by
-- recursion. The observer syntax has no access to this witness.
module Cartesian.ObserverModel where

open import Foundation hiding (cast)
import Cartesian.ObserverUnivalence as U₀
open import Cartesian.PointedGlue using (Univalence)
open import Purity.Lattice using (Purity; pure; runtime)
open import Cartesian.ObserverSyntax using (module Language)
open import Cartesian.Paired using (Pair; FamilyAt; Section; Value; Π; extend; constant; universe; families;
                                    module Change)
open import Cartesian.Isolation using (discrete)
open import Cartesian.Higher using (encode) renaming (decode to apply-iso)
open import Cartesian.CallOrder using (module Extra)
open import Cartesian.Container using (IsSet)
import Cartesian.ObserverOperations as O
import Cartesian.ObserverEquality as E
import Cartesian.Graded as G
import Cartesian.CallOrder as C
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules)

module For (M : Rules) (S : Signature) (s : IsSet (Command S)) (J V : Set) (univ : ∀ {i} → Univalence i) where
  open Language S
  open G.For M S s using (grade; Body; module Chain; module Over; module ChangeOf)
  open C.For M S s using (module Call; module Prefix)
  module Operators = O.For M S s using (ask; diverge; module OverInput)
  module Equals = E.Model V using (module Both)
  private
    reindex-arrow : ∀ {h k i j} (Γ : Pair J h) (Δ : Pair J k)
      (σ : Value (Π Δ (constant Δ Γ))) (A : FamilyAt Γ i) (B : FamilyAt (extend Γ A) j)
      (p : Purity) →
      let A′ = Change.reindex id Γ Δ σ A
          B′ = Change.reindex id (extend Γ A) (extend Δ A′) (Change.under id Γ Δ σ A) B
      in Change.reindex id Γ Δ σ (Over.With.Arrow Γ A B p) ≡ Over.With.Arrow Δ A′ B′ p
    reindex-arrow Γ Δ σ A B pure = refl
    reindex-arrow Γ Δ σ A B runtime = refl

  Env : Ctx g → Pair J g
  ty : Ty Γ i → FamilyAt (Env Γ) i
  sub : Sub Δ Γ → Value (Π (Env Δ) (constant (Env Δ) (Env Γ)))
  term : Tm Γ p A → Body p (Env Γ) (ty A)
  equal : {A B : Ty Γ i} → A ≈ B → ty A ≡ ty B

  expansion : {A B C : Ty Γ i} → Shape A B C →
    ty C ≡ U₀.Predicate.equivalence V (Env Γ) (ty A) (ty B)

  Env ε = discrete ⊤ J
  Env (Γ ▻ A) = extend (Env Γ) (ty A)

  ty {Γ = Γ} (atom X) = O.AtContext.base (Env Γ) X
  ty {Γ = Γ} (U i) = constant (Env Γ) (universe J i)
  ty {Γ = Γ} (El a) = encode (families (Env Γ) _) (term a)
  ty {Γ = Γ} (Arr p A B) = Over.With.Arrow (Env Γ) (ty A) (ty B) p
  ty {Γ = Γ} (Sum A B) = Chain.result (Env Γ) (ty A) (ty B)
  ty {Γ = Γ} (Eq {A = A} k a b) = Equals.Both.eq (Env Γ) (ty A) (term a) k (term b)
  ty {Γ = Δ} (_[_] {Γ = Γ} A σ) = Change.reindex id (Env Γ) (Env Δ) (sub σ) (ty A)

  sub (drop {Γ = Γ} {A = A}) = Extra.drop (Env Γ) (ty A)
  sub (single {Γ = Γ} {A = A} a) = Extra.insert (Env Γ) (ty A) (term a)
  sub (under {Δ = Δ} {Γ = Γ} σ A) = Change.under id (Env Γ) (Env Δ) (sub σ) (ty A)

  term (top {Γ = Γ} {A = A}) = Extra.variable₀ (Env Γ) (ty A)
  term {p = p} (use {Γ = Γ} {A = A} {Δ = Δ} a σ) =
    ChangeOf.Input.body id (Env Γ) (Env Δ) (sub σ) (ty A) p (term a)
  term {Γ = Γ} (literal x) = O.AtContext.literal (Env Γ) x
  term {Γ = Γ} (map-atom f a) = O.AtContext.map-atom (Env Γ) f (term a)
  term {Γ = Γ} {p = p} {A = A} (choose b a c) =
    O.AtContext.choose (Env Γ) (grade p (Env Γ) (ty A)) (term b) (term a) (term c)
  term {Γ = Γ} (code A) = apply-iso (families (Env Γ) _) (ty A)
  term {Γ = Γ} (lam {A = A} {p = p} {B = B} b) =
    encode (Over.With.abstracts (Env Γ) (ty A) (ty B) p) (term b)
  term {Γ = Γ} (app {t = t} {A = A} {B = B} f a) =
    Operators.OverInput.app (Env Γ) (ty A) (ty B) t (term f) (term a)
  term {Γ = Γ} (call {p = p} {t = t} {A = A} {B = B} {q = q} f a) =
    Call.call (Env Γ) (ty A) (ty B) p q t (term f) (term a)
  term {Γ = Γ} (let-in {p = p} {A = A} {q = q} {C = B} a b) =
    Prefix.run (Env Γ) (ty A) (ty B) p q (term a) (term b)
  term {Γ = Γ} {A = A} (raise h a) = Over.up (Env Γ) (ty A) h (term a)
  term {Γ = Γ} (widen {A = A} {B = B} h f) = Chain.widen (Env Γ) (ty A) (ty B) h (term f)
  term {Γ = Γ} (ask c) = Operators.ask (Env Γ) c
  term {Γ = Γ} {A = A} diverge = Operators.diverge (Env Γ) (ty A)
  term {Γ = Γ} (pack {A = A} {B = B} a b) = Operators.OverInput.pack (Env Γ) (ty A) (ty B) (term a) (term b)
  term {Γ = Γ} (first {A = A} {B = B} c) = Operators.OverInput.one (Env Γ) (ty A) (ty B) (term c)
  term {Γ = Γ} (second {A = A} {B = B} c) = Operators.OverInput.two (Env Γ) (ty A) (ty B) (term c)
  term {Γ = Γ} (same {A = A} k a) = Equals.Both.same (Env Γ) (ty A) (term a) k
  term {Γ = Γ} (convert {A = A} {a = a} {b = b} {k = k} e h) =
    Equals.Both.convert (Env Γ) (ty A) (term a) k h (term b) (term e)
  term {Γ = Γ} (transport {A = A} {k = k} {a = a} {b = b} D e z) =
    Equals.Both.Along.move (Env Γ) (ty A) (term a) (ty D) k (term b) (term e) (term z)
  term {Γ = Γ} (make-path {A = A} {B = B} h e) =
    U₀.For.inverse M V univ (Env Γ) (ty A) (ty B)
      (subst (Section (Env Γ)) (expansion h) (term e))
  term {Γ = Γ} (make-equiv {A = A} {B = B} h p) =
    subst (Section (Env Γ)) (sym (expansion h))
      (U₀.For.forward M V univ (Env Γ) (ty A) (ty B) (term p))
  term {Γ = Γ} {p = p} (cast e a) = subst (Body p (Env Γ)) (equal e) (term a)

  equal same-type = refl
  equal (inverse e) = sym (equal e)
  equal (then e f) = trans (equal e) (equal f)
  equal decode = refl
  equal atom-sub = refl
  equal U-sub = refl
  equal (sub-cong {Γ = Γ} {Δ = Δ} e σ) =
    cong (Change.reindex id (Env Γ) (Env Δ) (sub σ)) (equal e)
  equal (cancel a) = refl
  equal (map-sub σ) = refl
  equal (eq-sub σ) = refl
  equal (codes-sub σ) = refl
  equal (decode-at A) = refl
  equal (arr-sub {Δ = Δ} {Γ = Γ} {p = p} {A = A} {B = B} σ) =
    reindex-arrow (Env Γ) (Env Δ) (sub σ) (ty A) (ty B) p
  equal (sum-sub σ) = refl

  expansion expanded = refl
