{-# OPTIONS --safe --without-K --two-level #-}

-- Interpret every derivation twice, producing the comparison by
-- recursion. The observer syntax has no access to this witness.
module Cartesian.ObserverModel where

open import Foundation hiding (cast)
import Cartesian.ObserverUnivalence as U₀
open import Cartesian.PointedGlue using (Univalence)
open import Purity.Lattice using (Purity; pure; runtime)
open import Cartesian.ObserverSyntax using (module Language; line; strict)
open import Cartesian.Paired using (Pair; FamilyAt; Section; Value; Π; extend; constant; universe; families;
                                    module Change; module Products)
open import Cartesian.Isolation using (discrete)
open import Cartesian.Higher using (encode; back; forth) renaming (decode to apply-iso)
open import Cartesian.CallOrder using (module Extra)
open import Cartesian.Container using (IsSet)
import Cartesian.ObserverOperations as O
import Cartesian.ObserverEquality as E
import Cartesian.ObserverInduction as I
import Cartesian.ObserverFunction as F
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
  module Induction = I.For V using (module Based; module Laws)
  private
    change-equality : ∀ {g i} (Γ : Pair J g) {A B : FamilyAt Γ i} k (x y : Section Γ A) (p : A ≡ B) →
      Equals.Both.eq Γ A x k y ≡ Equals.Both.eq Γ B (subst (Section Γ) p x) k (subst (Section Γ) p y)
    change-equality Γ k x y refl = refl

    applied-at : ∀ {g j h} {X : Set h} (Γ : Pair J g) (B : X → FamilyAt Γ j)
      (f : ∀ x → Section Γ (B x)) {x y} (p : x ≡ y) →
      subst (Section Γ) (cong B p) (f x) ≡ f y
    applied-at Γ B f refl = refl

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

  computation : ∀ {a b : Tm Γ pure A} → a ≃ b → term a ≡ term b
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
  ty (paths {Γ = Γ} {A = A} k a) = Induction.Based.paths (Env Γ) (ty A) (term a) k
  ty {Γ = Δ} (_[_] {Γ = Γ} A σ) = Change.reindex id (Env Γ) (Env Δ) (sub σ) (ty A)

  sub (drop {Γ = Γ} {A = A}) = Extra.drop (Env Γ) (ty A)
  sub (single {Γ = Γ} {A = A} a) = Extra.insert (Env Γ) (ty A) (term a)
  sub (at-proof {Γ = Γ} {A = A} {k = k} {a = a} {b = b} p) =
    Induction.Based.insert (Env Γ) (ty A) (term a) k (term b) (term p)
  sub (under {Δ = Δ} {Γ = Γ} σ A) = Change.under id (Env Γ) (Env Δ) (sub σ) (ty A)

  term (top {Γ = Γ} {A = A}) = Extra.variable₀ (Env Γ) (ty A)
  term (defined a) = term a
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
  term (apply-top {Γ = Γ} {A = A} {B = B} f) =
    apply-iso (Products.abstracts (Env Γ) (ty A) (ty B)) (term f)
  term {Γ = Γ} (funext {A = A} {B = B} {f = f} {g = g} p) =
    F.For.funext M V (Env Γ) (ty A) (ty B) (term f) (term g) (term p)
  term (pointwise {Γ = Γ} {A = A} {B = B} {f = f} {g = g} p) =
    F.For.pointwise M V (Env Γ) (ty A) (ty B) (term f) (term g) (term p)
  term (id-pointwise {Γ = Γ} {A = A} {B = B} {f = f} {g = g} p) =
    F.For.id-pointwise M V (Env Γ) (ty A) (ty B) (term f) (term g) (term p)
  term {Γ = Γ} (induct {A = A} {k = k} {a = a} {b = b} C d e) =
    Induction.Based.Motive.induct (Env Γ) (ty A) (term a) k (ty C) (term d) (term b) (term e)
  term {Γ = Γ} (weak-compute {A = A} {a = a} C d) =
    Induction.Laws.weak-β (Env Γ) (ty A) (term a) (ty C) (term d)
  term {Γ = Γ} (move-refl {A = A} {a = a} C d) =
    Induction.Laws.transport-β (Env Γ) (ty A) (term a) (ty C) (term d)
  term {Γ = Γ} (round {A = A} {k = k} {a = a} {b = b} e h) =
    Induction.Based.round (Env Γ) (ty A) (term a) k (term b) (term e) h
  term {Γ = Γ} (make-path {A = A} {B = B} h e) =
    U₀.For.inverse M V univ (Env Γ) (ty A) (ty B)
      (subst (Section (Env Γ)) (expansion h) (term e))
  term {Γ = Γ} (make-equiv {A = A} {B = B} h p) =
    subst (Section (Env Γ)) (sym (expansion h))
      (U₀.For.forward M V univ (Env Γ) (ty A) (ty B) (term p))
  term {Γ = Γ} {p = p} (cast e a) = subst (Body p (Env Γ)) (equal e) (term a)

  equal paths-eq = refl
  equal same-type = refl
  equal (inverse e) = sym (equal e)
  equal (then e f) = trans (equal e) (equal f)
  equal decode = refl
  equal atom-sub = refl
  equal U-sub = refl
  equal (sub-cong {Γ = Γ} {Δ = Δ} e σ) =
    cong (Change.reindex id (Env Γ) (Env Δ) (sub σ)) (equal e)
  equal (inst {Γ = Γ} {A = A} D e) =
    cong (λ x → Change.reindex id (extend (Env Γ) (ty A)) (Env Γ)
      (Extra.insert (Env Γ) (ty A) x) (ty D)) (computation e)
  equal (eq-cong {Γ = Γ} {A = A} {k = k} e f) =
    cong₂ (λ x y → Equals.Both.eq (Env Γ) (ty A) x k y) (computation e) (computation f)
  equal (eq-cast {Γ = Γ} {k = k} {a = a} {b = b} h) =
    change-equality (Env Γ) k (term a) (term b) (equal h)
  equal (decode-cong {Γ = Γ} p) = cong (encode (families (Env Γ) _)) (computation p)
  equal (cancel a) = refl
  equal (map-sub σ) = refl
  equal (eq-sub σ) = refl
  equal (codes-sub σ) = refl
  equal (decode-at A) = refl
  equal (arr-sub {Δ = Δ} {Γ = Γ} {p = p} {A = A} {B = B} σ) =
    reindex-arrow (Env Γ) (Env Δ) (sub σ) (ty A) (ty B) p
  equal (sum-sub σ) = refl

  -- Conversion preserves the whole paired interpretation, including
  -- the relation witness. These equalities are used by side checking.
  computation identical = refl
  computation (reverse p) = sym (computation p)
  computation (chain p q) = trans (computation p) (computation q)
  computation (code-cong {Γ = Γ} h) = cong (apply-iso (families (Env Γ) _)) (equal h)
  computation (reindex {Γ = Γ} {A = A} {Δ = Δ} p σ) =
    cong (ChangeOf.Input.body id (Env Γ) (Env Δ) (sub σ) (ty A) pure) (computation p)
  computation (as-type {Γ = Γ} h p) = cong (subst (Section (Env Γ)) (equal h)) (computation p)
  computation (under-lam {Γ = Γ} {A = A} {B = B} p) =
    cong (encode (Products.abstracts (Env Γ) (ty A) (ty B))) (computation p)
  computation (app-cong {Γ = Γ} {A = A} {B = B} p a) =
    cong (λ f → Operators.OverInput.app (Env Γ) (ty A) (ty B) pure f (term a)) (computation p)
  computation (arg-cong {Γ = Γ} {A = A} {B = B} f p) = applied-at (Env Γ)
    (λ x → Change.reindex id (extend (Env Γ) (ty A)) (Env Γ) (Extra.insert (Env Γ) (ty A) x) (ty B))
    (Operators.OverInput.app (Env Γ) (ty A) (ty B) pure (term f)) (computation p)
  computation (on-map {Γ = Γ} {A = A} {C = C} p q) =
    cong₂ (Operators.OverInput.app (Env Γ) (ty A)
      (Change.reindex id (Env Γ) (extend (Env Γ) (ty A)) (Extra.drop (Env Γ) (ty A)) (ty C)) pure)
      (computation p) (computation q)
  computation (on-first {Γ = Γ} {A = A} {B = B} p) =
    cong (Operators.OverInput.one (Env Γ) (ty A) (ty B)) (computation p)
  computation (unfold _) = refl
  computation (β-var _) = refl
  computation (β-app _ _) = refl
  computation (β-let _ _) = refl
  computation (β-top _) = refl
  computation (η-pure _) = refl
  computation (β-first _ _) = refl
  computation (β-second _ _) = refl
  computation (η-sum _) = refl
  computation (β-true _ _) = refl
  computation (β-false _ _) = refl
  computation (β-id _ _) = refl
  computation (β-move _ _) = refl
  computation (β-to-path _) = refl
  computation (β-id-pointwise {Γ = Γ} {A = A} {B = B} f) =
    F.Refl.computes M V (Env Γ) (ty A) (ty B) (term f)
  computation (β-funext {Γ = Γ} {A = A} {B = B} {f = f} {g = g} h) =
    forth (F.For.correspondence M V (Env Γ) (ty A) (ty B) (term f) (term g)) (term h)
  computation (η-funext {Γ = Γ} {A = A} {B = B} {f = f} {g = g} p) =
    back (F.For.correspondence M V (Env Γ) (ty A) (ty B) (term f) (term g)) (term p)

  expansion expanded = refl

  -- Compare the interpreted syntax itself, including its proof
  -- of relatedness. These are equations in the model.
  module PureFunctions {g i j} {Γ : Ctx g} {A : Ty Γ i} {B : Ty (Γ ▻ A) j}
      (f h : Tm Γ pure (Arr pure A B)) where
    module Iso = F.For M V (Env Γ) (ty A) (ty B) (term f) (term h) using (correspondence)
    on-function : ∀ (e : Tm Γ pure (Eq line f h)) → term (funext (pointwise e)) ≡ term e
    on-function e = back Iso.correspondence (term e)
    on-input : ∀ (e : Tm (Γ ▻ A) pure (Eq line (apply-top f) (apply-top h))) →
      term (pointwise (funext e)) ≡ term e
    on-input e = forth Iso.correspondence (term e)
    on-refl : term (id-pointwise (same strict f)) ≡ term (same strict (apply-top f))
    on-refl = F.Refl.computes M V (Env Γ) (ty A) (ty B) (term f)

  strict-refl : ∀ {a : Tm Γ pure A} (C : Ty (Γ ▻ A ▻ paths strict a) j)
    (d : Tm Γ pure (C [ at-proof (same strict a) ])) →
    term (induct C d (same strict a)) ≡ term d
  strict-refl C d = refl
