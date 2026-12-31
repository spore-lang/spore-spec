{-# OPTIONS --safe --without-K --two-level #-}

-- A constructor test in the first field changes the next domain. The
-- machine still receives the whole input, including the tested field.
open import Inference.Program.Syntax using (module Language)

module Cartesian.ProgramIndexed {Name : Set} (D : Language.Program Name) where

open import Foundation
open Language Name using (Value; Term; neutral; pack; flag; match)
open import Inference.Program.Syntax using (tuple)
open import Cartesian.ProgramResult D using (Selection; Answer; both)
import Inference.Program.Motive D as Q
import Inference.Program.TypeFamily D as F
import Inference.Program.Substitution D as Sub
import Cartesian.ProgramBranches D as B
import Cartesian.ProgramElimination D as E
import Cartesian.ProgramSignature D as S
import Cartesian.ProgramGoal D as Goal
import Kernel.Spine as Spine
import Kernel.Pattern as P
import Kernel.Branch as Branch
import Syntax as K
import Model as M
import Arithmetic.Primitive as Bit
open K using (Ctx; _▻_; Tm; _[_]; _⟨_⟩)
open B using (Handler; Evaluation; returns)
open Q using (Substitution)

module Split {fuel cs rs} (domains : F.ByTag.Domains fuel cs rs)
    {g j} {Γ : Ctx g} {X Y : K.Ty Γ j}
    (fx : S.Field 0 (F.ByTag.Domains.L.domain fuel cs rs domains) X)
    (fy : S.Field 0 (F.ByTag.Domains.R.domain fuel cs rs domains) Y) where
  module I = F.ByTag.Domains fuel cs rs domains
  module Family = Branch.Condition X Y
  V = Family.motive
  pair = K.Σ K.Bool V

  -- The classifiers are computed by running the declaration on each
  -- tag. Conversion back to V(false) or V(true) is a kernel derivation.
  low = S.layout (S.last (S.convert fx (K.rev Family.on-false)))
  high = S.layout (S.last (S.convert fy (K.rev Family.on-true)))

  module Branches {q goal k r}
      (l : Handler fuel q I.lower goal) (h : Handler fuel q I.upper goal)
      {C : K.Ty (Γ ▻ pair) k} (origin : Goal.Read.Form (P.more {A = K.Bool} {B = V} P.last) goal C)
      (u : E.Codec (V [ K.single (K.bit false) ])) (v : E.Codec (V [ K.single (K.bit true) ]))
      (R : E.Relation C r) where
    module T = Branch.Boolean C
    module With (f : Tm Γ (P.arrows (S.Layout.telescope low) (T.L.local [ K.ident ])))
        (t : Tm Γ (P.arrows (S.Layout.telescope high) (T.R.local [ K.ident ]))) where
      module L = Handler.Interpret l low (E.end′ u) T.L.local
        (λ ρ → R (fst ρ , (false , snd ρ))) f
      module H = Handler.Interpret h high (E.end′ v) T.R.local
        (λ ρ → R (fst ρ , (true , snd ρ))) t
      open T.Branches L.body H.body public

      module After {d} {Δ : Ctx d} (τ : K.Sub Δ Γ) (η : M.Env Δ) (σ : Substitution) where
        γ = M.substitute τ η
        input = Bit.elim (λ b → M.interpret V (γ , b) → Value)
          (λ x → L.input (γ , x)) (λ y → H.input (γ , y))
        value = Bit.elim (λ b → (z : M.interpret V (γ , b)) → M.interpret C (γ , (b , z)))
          (λ x → M.sound L.body (γ , x)) (λ y → M.sound H.body (γ , y))
        for-tag = λ b → ∀ z → Evaluation fuel q σ (input b z)
          (R (γ , (b , z)) (value b z))

        module Realized (lf : L.Ready γ (σ (Handler.parameter l))) (ht : H.Ready γ (σ (Handler.parameter h))) where
          all : ∀ b → for-tag b
          all = Bit.elim for-tag (L.Realize.deliver γ σ lf) (H.Realize.deliver γ σ ht)

          eliminate : (s : Tm Γ pair) → let w = M.sound s γ in
            Evaluation fuel q σ (input (fst w) (snd w))
              (R (γ , w) (M.sound (term s ⟨ τ ⟩) η))
          eliminate s = all (fst (M.sound s γ)) (snd (M.sound s γ))
          checked = λ s → B.Presented.result origin R τ η s (Spine.fixed {x = term s ⟨ τ ⟩}) (eliminate s)

  -- If both branches return their second field, the motive is the
  -- classifier of that projection. The *type* program still runs on
  -- the first projection, with the same actual constructor as the
  -- value program. Its constant has moved past one newly opened slot.
  projected = match (F.ByTag.first fuel cs rs) rs
  module Project {t : Term}
      (l : Selection fuel cs projected t I.lower (suc I.L.i) (neutral 0))
      (h : Selection fuel cs projected t I.upper (suc I.R.i) (neutral 0))
      (encode : E.Codec V) where
    open P.Project {h = P.more {A = K.Bool} {B = V} P.last} (P.later P.sole) public

    module After {d r} {Δ : Ctx d} (τ : K.Sub Δ Γ) (η : M.Env Δ) (σ : Substitution)
        (code : Set j → Value → Set r)
        (f : code (M.interpret X (M.substitute τ η)) (σ I.L.i))
        (u : code (M.interpret Y (M.substitute τ η)) (σ I.R.i)) where
      γ = M.substitute τ η
      us = Sub.env σ (Q.variables 0 (length cs))
      input = λ b x → pack tuple (flag b) (encode (γ , b) x)
      for-tag = λ b → (x : M.interpret V (γ , b)) → Answer projected t us (input b x)
        (code (M.interpret V (γ , b))) (λ v → encode (γ , b) x ≡ v)

      private
        arm : ∀ b (p : Q.T.Pattern) i →
          Selection fuel cs projected t (Q.form (Q.indexed b) (p ∷ [])) (suc i) (neutral 0) →
          code (M.interpret V (γ , b)) (σ i) → for-tag b
        arm b p i a ok x = both (returns _ U.compute ok) (returns _ U.evaluate refl)
          where
          module U = Selection.Use a (encode (γ , b) x ∷ []) refl σ

      all : ∀ b → for-tag b
      all = Bit.elim for-tag (arm false I.L.domain I.L.i l f) (arm true I.R.domain I.R.i h u)

      eliminate : (s : Tm Γ pair) → let b , x = M.sound s γ in
        Answer projected t us (input b x) (code (M.interpret (motive [ K.single s ] [ τ ]) η))
          (λ v → encode (γ , b) (M.sound (result s ⟨ τ ⟩) η) ≡ v)
      eliminate s = all (fst (M.sound s γ)) (snd (M.sound s γ))
