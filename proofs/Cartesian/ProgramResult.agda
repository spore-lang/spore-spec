{-# OPTIONS --safe --without-K --two-level #-}

-- When the result type itself inspects the subject, derive two runs.
-- They may take different paths and capture completely different
-- fields. Only the original subject is shared.
open import Inference.Program.Syntax using (module Language; Side; left; right)

module Cartesian.ProgramResult {Name : Set} (D : Language.Program Name) where

open import Agda.Primitive using (SSetω)
open import Foundation
open Language Name using (Term; Env; Value; neutral; one)
open import Inference.Program.Machine D using (run; return; _▷_; _↝_)
open import Inference.Program.Elimination D using (actual-arguments; ready)
open import Evidence.Decision using (Witness)
open import Cartesian.ProgramBranches D using (Outcome; returns)
import Inference.Program.Motive D as Q
import Inference.Program.TypeFamily D as Types
import Inference.Program.Substitution D as Sub
import Cartesian.ProgramElimination D as E
import Cartesian.ProgramSignature D as S
import Kernel.Pattern as P
import Kernel.Branch as B
import Syntax as K
import Model as M
open K using (Ctx; _▻_; Tm; _[_]; _⟨_⟩)
open Q using (Substitution; prefix; make; alternative; form; module Constructor)
open S.Layout using (telescope; subject)

private
  variable
    g i d : Level
    Γ : Ctx g
    f b : Term
    side : Side
    fuel m n : ℕ
    ts : List Q.T.Pattern

  constants = Q.T.rigid Q.unit-type ∷ []

question : List Q.T.Pattern → Term → Term → Q.Source
question cs f b = Q.source [] (Q.computed cs f) b

-- Ask the same checker as for an abstract family. Keep the actual
-- type selection from that derivation, with no second evaluator.
record Selection (fuel : ℕ) (cs : List Q.T.Pattern) (f b : Term) (c : Q.Constructor) (m : ℕ) (v : Value) : Set where
  constructor selected
  field
    found : Witness (Q.Review.inspect fuel (question cs f b) c)
    accepted : Q.Review.Found.verdict fuel (question cs f b) c found ≡ true
  module Defined = Types.AtConstructor fuel cs f c
  field
    formed : Witness Defined.Formation.inspect
    classified : Defined.Formation.Found.verdict formed ≡ true
  module Formation = Defined.Formation.Found formed
  module Typing = Formation.Accepted classified
  module V = Q.Review.Found fuel (question cs f b) c found
  module Checked = V.Accepted accepted
  module F = Q.Compute.Reduction (Q.reduction V.computes)
  same = Defined.same-branch Formation.evidence (Q.reduction V.computes)
  field
    type-slot : F.i ≡ m
    operator : V.operator ≡ v
    args : V.arguments ≡ []

  module Use (xs : Env) (h : length (Constructor.types c) ≡ length xs) (σ : Substitution) where
    q = make (Constructor.head c) xs
    ξ = prefix xs σ

    compute : ∀ k → (run f (q ∷ Sub.env σ (Q.variables 0 (length cs))) ▷ k) ↝ (return (ξ m) ▷ k)
    compute k = subst (λ y → (run f (q ∷ Sub.env σ (Q.variables 0 (length cs))) ▷ k) ↝ (return (ξ y) ▷ k)) type-slot
      (F.on-input xs h σ k)

    evaluate : ∀ k → (run b (q ∷ []) ▷ k) ↝ (return (Sub.val ξ v) ▷ k)
    evaluate k = subst (λ ys → (run b ys ▷ k) ↝ (return (Sub.val ξ v) ▷ k))
      (Constructor.open-at c 0 xs h σ) (V.finishes ξ
        (actual-arguments (cong (Sub.val ξ) operator) (cong (Sub.env ξ) args) ready) k)

-- The relation for a code can differ from the relation for one of its
-- inhabitants. Neither requires injectivity of the chosen encoding.
record Answer {r} (f b : Term) (us : Env) (p : Value) (F : Value → Set r) (V : Value → Set) : Set r where
  constructor both
  field
    classifier : Outcome f (p ∷ us) F
    result : Outcome b (p ∷ []) V

record Arm {g} {Γ : Ctx g} (f b : Term) (σ : Substitution) (s : Side)
    {ts} (layout : S.Layout Γ ts) (fs : E.Codecs (telescope layout)) : SSetω where
  constructor arm
  Ω = Γ ▻ subject layout
  δ = M.substitute (P.split (telescope layout))
  input = λ ρ → make (alternative s) (E.encode fs (δ ρ))
  field
    classifier : K.Ty Ω lzero
    body : Tm Ω classifier
    codes : E.Relation (K.U {Γ = Ω} lzero) lzero
    results : E.Relation classifier lzero
    answer : ∀ ρ → Answer f b (σ 0 ∷ []) (input ρ)
      (codes ρ (M.interpret classifier ρ)) (results ρ (M.sound body ρ))

empty : Selection fuel constants f b (form (alternative side) []) 0 one → ∀ σ →
  Arm {Γ = Γ} f b σ side (S.layout S.empty) E.vacant
empty {Γ = Γ} a σ = arm K.Unit K.unit (λ _ _ v → σ 0 ≡ v) (λ _ _ v → one ≡ v)
  (λ ρ → both (returns (σ 0) U.compute refl) (returns one U.evaluate refl))
  where
  module U = Selection.Use a [] refl σ

project : {layout : S.Layout Γ ts} {A : K.Ty (S.Layout.opened layout) i}
    {B′ : K.Ty (S.Layout.opened layout) lzero}
    (p : P.Position (telescope layout) m A) (q : P.Position (telescope layout) n B′) →
    P.Decodes (P.project p) B′ →
    Selection fuel constants f b (form (alternative side) ts) m (neutral n) →
    (fs : E.Codecs (telescope layout)) → ∀ σ → Arm f b σ side layout fs
project {Γ = Γ} {m = m} {layout = layout} {B′ = D′} p q dec a fs σ =
  arm (D′ [ P.split h ]) (P.project q ⟨ P.split h ⟩)
    (λ ρ X → E.read-at fs p (δ ρ) (P.as-code dec (δ ρ) X))
    (λ ρ → E.read-at fs q (δ ρ)) proof
  where
  h = telescope layout
  δ = M.substitute (P.split h)
  module Given (ρ : M.Env (Γ ▻ subject layout)) where
    xs = E.encode fs (δ ρ)
    arity = trans (sym (S.size (S.Layout.signature layout))) (E.width fs (δ ρ))
    module U = Selection.Use a xs arity σ
    answer = both
      (returns _ U.compute (subst (λ x → E.read-at fs p (δ ρ) x (prefix xs σ m))
        (sym (P.decoded dec (δ ρ))) (E.lookup fs p (δ ρ) σ)))
      (returns _ U.evaluate (E.lookup fs q (δ ρ) σ))
  proof = Given.answer

-- The kernel computes the type by ordinary elimination into U, then
-- casts the two values by the resulting conversions. Only this proof
-- splits the interpreted input. The caller may still be neutral.
module Cases {g f b σ} {Γ : Ctx g} {xs ys} {a : S.Layout Γ xs} {d : S.Layout Γ ys}
    {fs : E.Codecs (telescope a)} {gs : E.Codecs (telescope d)}
    (l : Arm f b σ left a fs) (r : Arm f b σ right d gs) where
  module L = Arm l
  module R = Arm r
  module Family = B.Family L.classifier R.classifier
  open Family.With L.body R.body public

  carrier = K.Either (subject a) (subject d)

  module AtCaller (γ : M.Env Γ) where
    input = M.either-elim (λ _ → Value) (λ x → L.input (γ , x)) (λ y → R.input (γ , y))
    codes = M.either-elim (λ _ → Set → Value → Set) (λ x → L.codes (γ , x)) (λ y → R.codes (γ , y))
    results = M.either-elim (λ z → M.interpret Family.motive (γ , z) → Value → Set)
      (λ x → L.results (γ , x)) (λ y → R.results (γ , y))

    at-value = λ z → Answer f b (σ 0 ∷ []) (input z) (codes z (M.sound Family.family (γ , z)))
      (results z (M.either-elim (λ u → M.interpret Family.motive (γ , u))
        (λ x → M.sound L.body (γ , x)) (λ y → M.sound R.body (γ , y)) z))
    all : ∀ z → at-value z
    all = M.either-elim at-value (λ x → L.answer (γ , x)) (λ y → R.answer (γ , y))

  module AfterBoth {e} {Δ : Ctx e} (τ : K.Sub Δ Γ) (η : M.Env Δ) (s : Tm Γ carrier) where
    γ = M.substitute τ η
    z = M.sound s γ
    open AtCaller γ
    eliminate : Answer f b (σ 0 ∷ []) (input z)
      (codes z (M.sound (Family.family ⟨ K.single s ⟩ ⟨ τ ⟩) η))
      (results z (M.sound (on-value s ⟨ τ ⟩) η))
    eliminate = all z
