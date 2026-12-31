{-# OPTIONS --safe --without-K --two-level #-}

-- A field with its own dependent payload can classify the following
-- field. Use the same constructor for the type program, the specialized
-- value branch and the argument of the result family.
open import Inference.Program.Syntax using (module Language; left; right; tuple; hit)

module Cartesian.ProgramTagged {Name : Set} (D : Language.Program Name) where

open import Agda.Primitive using (SSetω)
open import Foundation
open Language Name using (Value; Env; Term; pack; neutral; match)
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
open K using (Ctx; _▻_; Tm; _[_]; _⟨_⟩; _≈_)
open S.Layout using (telescope; subject; opened)
open B using (Handler; Evaluation; Outcome; returns)
open Q using (Substitution; prefix; variables; alternative; form; module T)

-- A computed type can select a declared type constant or a slot
-- containing a type. In the second case the projection is decoded
-- under exactly the weakenings of that slot in the opened telescope.
data Classifier {g} {Γ : Ctx g} {ts} (a : S.Layout Γ ts) (cs : List T.Pattern) :
    ℕ → T.Pattern → K.Ty (Γ ▻ subject a) lzero → SSetω where
  constant : ∀ k {t} {A : K.Ty Γ lzero} → T.lookup k cs ≡ hit t → S.Field 0 t A →
    Classifier a cs (length ts + k) t (A [ K.wk ])
  decode : ∀ {i j} {A : K.Ty (opened a) j} {X : K.Ty (opened a) lzero}
      (p : P.Position (telescope a) i A) → P.Decodes (P.project p) X →
    Classifier a cs i (T.prior i) (X [ P.split (telescope a) ])

-- Extending a constructor with one more field shifts the constants
-- but leaves the positions of types in its own payload unchanged.
slot : ∀ {g} {Γ : Ctx g} {ts cs n t} {a : S.Layout Γ ts} {X} → Classifier a cs n t X → ℕ
slot {ts = ts} {t = t} (constant k known f) = length (ts ++ t ∷ []) + k
slot (decode {i} p d) = i

private
  longer : ∀ {X : Set} (xs : List X) v → length (xs ++ v ∷ []) ≡ suc (length xs)
  longer [] v = refl
  longer (_ ∷ xs) v = cong suc (longer xs v)

  append-one : ∀ (ts : List T.Pattern) (xs : Env) → length ts ≡ length xs →
    ∀ t v → length (ts ++ t ∷ []) ≡ length (xs ++ v ∷ [])
  append-one ts xs p t v = trans (longer ts t) (trans (cong suc p) (sym (longer xs v)))

  extend-prefix : ∀ xs ys σ i → prefix (xs ++ ys) σ i ≡ prefix xs (prefix ys σ) i
  extend-prefix [] ys σ i = refl
  extend-prefix (_ ∷ xs) ys σ zero = refl
  extend-prefix (_ ∷ xs) ys σ (suc i) = extend-prefix xs ys σ i

  last-value : ∀ xs y σ → prefix (xs ++ y ∷ []) σ (length xs) ≡ y
  last-value [] y σ = refl
  last-value (_ ∷ xs) y σ = last-value xs y σ

  module Codes {g} {Γ : Ctx g} {ts cs} (a : S.Layout Γ ts) (fs : E.Codecs (telescope a))
      (χ : Substitution) (ρ : M.Env (Γ ▻ subject a)) where
    δ = M.substitute (P.split (telescope a)) ρ
    xs = E.encode fs δ
    count = trans (sym (S.size (S.Layout.signature a))) (E.width fs δ)

    read : ∀ {n t X} → Classifier a cs n t X → Set → Value → Set
    read (constant k known f) A v = χ k ≡ v
    read (decode p d) A v = E.read-at fs p δ (P.as-code d δ A) v

    key : ∀ {n t X} (m : Classifier a cs n t X) → read m (M.interpret X ρ) (prefix xs χ n)
    key (constant k known f) = sym (trans (cong (λ n → prefix xs χ (n + k)) count) (Q.outside xs χ k))
    key (decode {i} p d) = subst (λ x → E.read-at fs p δ x (prefix xs χ i))
      (sym (P.decoded d δ)) (E.lookup fs p δ χ)

    key′ : ∀ {n t X} (m : Classifier a cs n t X) v →
      read m (M.interpret X ρ) (prefix (xs ++ v ∷ []) χ (slot m))
    key′ {t = t} (constant k known f) v = sym (trans
      (cong (λ n → prefix (xs ++ v ∷ []) χ (n + k)) (append-one ts xs count t v)) (Q.outside (xs ++ v ∷ []) χ k))
    key′ (decode {i} {X = X} p d) v = subst (E.read-at fs p δ (P.as-code d δ (M.interpret X δ)))
      (sym (extend-prefix xs (v ∷ []) χ i))
      (subst (λ x → E.read-at fs p δ x (prefix xs (prefix (v ∷ []) χ) i))
        (sym (P.decoded d δ)) (E.lookup fs p δ (prefix (v ∷ []) χ)))

module Payload {fuel cs f side ts} {g} {Γ : Ctx g} (a : S.Layout Γ ts)
    (step : Q.Compute.Reduction fuel (form (alternative side) ts) cs f)
    {X : K.Ty (Γ ▻ subject a) lzero}
    (m : Classifier a cs (Q.Compute.Reduction.i step) (Q.Compute.Reduction.domain step) X)
    (fs : E.Codecs (telescope a)) {V : K.Ty (Γ ▻ subject a) lzero}
    (conv : V ≈ X) (u : E.Codec V) where
  private module G = Q.Compute.Reduction step using (i; domain; on-input)
  ctor = Q.extend (form (alternative side) ts) (G.domain ∷ [])
  Ω = Γ ▻ subject a
  elements : M.Env Ω → Env
  elements ρ = E.encode fs (M.substitute (P.split (telescope a)) ρ)

  arity : ∀ ρ → length ts ≡ length (elements ρ)
  arity ρ = trans (sym (S.size (S.Layout.signature a))) (E.width fs (M.substitute (P.split (telescope a)) ρ))

  tag = λ ρ → Q.make (alternative side) (elements ρ)
  full : M.Env (Ω ▻ V) → Value
  full ρ = pack tuple (tag (fst ρ)) (u (fst ρ) (snd ρ))

  -- In addition to the machine code, retain the actual kernel
  -- classifier. Its equality to the next domain follows from beta.
  describes : M.Env Ω → Substitution → Set → Value → Set (lsuc lzero)
  describes ρ χ A v = (A ≡ M.interpret X ρ) × Codes.read {cs = cs} a fs χ ρ m A v

  classify : ∀ ρ χ → Outcome f (tag ρ ∷ Sub.env χ (variables 0 (length cs)))
    (describes ρ χ (M.interpret V ρ))
  classify ρ χ = returns _ (G.on-input (elements ρ) (arity ρ) χ)
    (e , subst (λ A → Codes.read {cs = cs} a fs χ ρ m A (prefix (elements ρ) χ G.i)) (sym e) (Codes.key {cs = cs} a fs χ ρ m))
    where
    e = cong (λ F → F ρ) (M.conversion conv)

  values : M.Env (Ω ▻ V) → Env
  values ρ = elements (fst ρ) ++ u (fst ρ) (snd ρ) ∷ []

  private
    count : ∀ ρ → length (ts ++ G.domain ∷ []) ≡ length (values ρ)
    count ρ = append-one ts (elements (fst ρ)) (arity (fst ρ)) G.domain (u (fst ρ) (snd ρ))

    assembled : ∀ ρ → Q.make (Q.prefixed (alternative side) (length ts)) (values ρ) ≡ full ρ
    assembled ρ rewrite arity (fst ρ) | Q.join (elements (fst ρ)) (u (fst ρ) (snd ρ) ∷ []) = refl

  module Select {f′ b} (s : Selection fuel cs f′ b ctor (slot m) (neutral (length ts))) where
    deliver : ∀ ρ σ → Answer f′ b (Sub.env σ (variables 0 (length cs))) (full ρ)
      (describes (fst ρ) σ (M.interpret V (fst ρ))) (λ v → u (fst ρ) (snd ρ) ≡ v)
    deliver ρ σ = subst (λ p → Answer f′ b (Sub.env σ (variables 0 (length cs))) p
        (describes (fst ρ) σ (M.interpret V (fst ρ))) (λ v → u (fst ρ) (snd ρ) ≡ v))
      (assembled ρ) (both (returns _ U.compute classified) (returns _ U.evaluate (sym at)))
      where
      module U = Selection.Use s (values ρ) (count ρ) σ
      module O = Codes {cs = cs} a fs σ (fst ρ)
      w = u (fst ρ) (snd ρ)
      e = cong (λ F → F (fst ρ)) (M.conversion conv)
      classified = e , subst (λ A → O.read m A (prefix (values ρ) σ (slot m))) (sym e) (O.key′ m w)
      at : prefix (values ρ) σ (length ts) ≡ w
      at = trans (cong (prefix (values ρ) σ) (arity (fst ρ))) (last-value (elements (fst ρ)) w σ)

  module Apply {q goal k r} (C : K.Ty (Ω ▻ V) k) (R : E.Relation C r)
      (h : Handler fuel q ctor goal) where
    private module Step = E.Successive fs (E.end′ u) C R using (signature; module With; module FromFields)
    open Step public using (signature; module FromFields)
    module With (b : Tm Γ signature) where
      private module W = Step.With b using (body; Ready; module Apply)
      open W public using (body; Ready)

      deliver : ∀ ρ σ → Ready (fst (fst ρ)) (σ (Handler.parameter h)) →
        Evaluation fuel q σ (full ρ) (R ρ (M.sound body ρ))
      deliver ρ σ ok = subst (λ x → Evaluation fuel q σ x (R ρ (M.sound body ρ)))
        (assembled ρ) (Handler.resume-call h (values ρ) (count ρ) σ A.gives A.preserves)
        where
        module A = W.Apply ρ (σ (Handler.parameter h)) ok

-- The entire pair can occur in the result, including values of
-- dependent fields. There is no constraint that C inspect only the
-- tag, or factor through the type of its second component.
module Cases {fuel cs rs xs ys} (d : F.ByCases.Domains fuel cs rs xs ys)
    {g} {Γ : Ctx g} (a : S.Layout Γ xs) (b : S.Layout Γ ys)
    {X : K.Ty (Γ ▻ subject a) lzero} {Y : K.Ty (Γ ▻ subject b) lzero}
    (ma : Classifier a cs (F.ByCases.Domains.L.i fuel cs rs xs ys d) (F.ByCases.Domains.L.domain fuel cs rs xs ys d) X)
    (mb : Classifier b cs (F.ByCases.Domains.R.i fuel cs rs xs ys d) (F.ByCases.Domains.R.domain fuel cs rs xs ys d) Y) where
  private
    module I = F.ByCases.Domains fuel cs rs xs ys d using (lower; upper; first-result; second-result)
    module Family = Branch.Family X Y using (motive; on-left; on-right)
  V = Family.motive
  pair = K.Σ (K.Either (subject a) (subject b)) V

  projected = match (F.ByCases.first fuel cs rs xs ys) rs

  -- A projection needs no assumptions about external functions.
  -- The type and value definitions may inspect the input in opposite
  -- orders. Both must select the declared slots at this same input.
  module Project {b′ : Term}
      (l : Selection fuel cs projected b′ I.lower (slot ma) (neutral (length xs)))
      (h : Selection fuel cs projected b′ I.upper (slot mb) (neutral (length ys)))
      (fs : E.Codecs (telescope a)) (gs : E.Codecs (telescope b))
      (u : E.Codec V) where
    open P.Project {h = P.more {A = K.Either (subject a) (subject b)} {B = V} P.last} (P.later P.sole) public
    private
      module L = Payload a I.first-result ma fs Family.on-left (λ ρ → u (fst ρ , inl (snd ρ)))
        using (describes; tag; module Select)
      module H = Payload b I.second-result mb gs Family.on-right (λ ρ → u (fst ρ , inr (snd ρ)))
        using (describes; tag; module Select)
    module After {e} {Δ : Ctx e} (τ : K.Sub Δ Γ) (η : M.Env Δ) (σ : Substitution) where
      γ = M.substitute τ η
      us = Sub.env σ (variables 0 (length cs))
      codes = M.either-elim (λ _ → Set → Value → Set (lsuc lzero))
        (λ x → L.describes (γ , x) σ) (λ y → H.describes (γ , y) σ)
      tag = M.either-elim (λ _ → Value) (λ x → L.tag (γ , x)) (λ y → H.tag (γ , y))
      input = λ z w → pack tuple (tag z) (u (γ , z) w)
      for-tag = λ z → (w : M.interpret V (γ , z)) → Answer projected b′ us (input z w)
        (codes z (M.interpret V (γ , z))) (λ v → u (γ , z) w ≡ v)

      all : ∀ z → for-tag z
      all = M.either-elim for-tag (λ x w → L.Select.deliver l ((γ , x) , w) σ)
        (λ y w → H.Select.deliver h ((γ , y) , w) σ)

      eliminate : (s : Tm Γ pair) → let z , w = M.sound s γ in
        Answer projected b′ us (input z w) (codes z (M.interpret (motive [ K.single s ] [ τ ]) η))
          (λ v → u (γ , z) (M.sound (result s ⟨ τ ⟩) η) ≡ v)
      eliminate s = let z , w = M.sound s γ in all z w

  module Branches {q goal k r}
      (l : Handler fuel q I.lower goal) (h : Handler fuel q I.upper goal)
      {C : K.Ty (Γ ▻ pair) k}
      (origin : Goal.Read.Form (P.more {A = K.Either (subject a) (subject b)} {B = V} P.last) goal C)
      (fs : E.Codecs (telescope a)) (gs : E.Codecs (telescope b))
      (u : E.Codec (V [ K.at-left (subject b) ])) (v : E.Codec (V [ K.at-right (subject a) ]))
      (R : E.Relation C r) where
    private
      module Tails = Branch.Tagged C
      module First = Payload a I.first-result ma fs Family.on-left u
        using (tag; describes; full; classify; module Apply)
      module Second = Payload b I.second-result mb gs Family.on-right v
        using (tag; describes; full; classify; module Apply)
      module L = First.Apply Tails.L.local
        (λ ρ → R (fst (fst ρ) , (inl (snd (fst ρ)) , snd ρ))) l
      module H = Second.Apply Tails.R.local
        (λ ρ → R (fst (fst ρ) , (inr (snd (fst ρ)) , snd ρ))) h

    module With (x : Tm Γ L.signature) (y : Tm Γ H.signature) where
      module A = L.With x using (Ready; body; deliver)
      module Z = H.With y using (Ready; body; deliver)
      open Tails.Branches A.body Z.body public using (term; left-step; right-step; on-left; on-right)

      module After {e} {Δ : Ctx e} (τ : K.Sub Δ Γ) (η : M.Env Δ)
          (χ σ : Substitution) where
        γ = M.substitute τ η
        tag = M.either-elim (λ _ → Value) (λ x → First.tag (γ , x)) (λ y → Second.tag (γ , y))
        us = Sub.env χ (variables 0 (length cs))
        codes = M.either-elim (λ _ → Set → Value → Set (lsuc lzero))
          (λ x → First.describes (γ , x) χ) (λ y → Second.describes (γ , y) χ)
        input = M.either-elim (λ z → M.interpret V (γ , z) → Value)
          (λ x w → First.full ((γ , x) , w)) (λ y w → Second.full ((γ , y) , w))
        value = M.either-elim (λ z → (w : M.interpret V (γ , z)) → M.interpret C (γ , (z , w)))
          (λ x w → M.sound A.body ((γ , x) , w)) (λ y w → M.sound Z.body ((γ , y) , w))

        classifier = λ z → Outcome (F.ByCases.definition fuel cs rs xs ys) (tag z ∷ us)
          (codes z (M.interpret V (γ , z)))
        classify : ∀ z → classifier z
        classify = M.either-elim classifier (λ x → First.classify (γ , x) χ) (λ y → Second.classify (γ , y) χ)

        for-tag = λ z → ∀ w → Evaluation fuel q σ (input z w)
          (R (γ , (z , w)) (value z w))
        module Realized (lx : A.Ready γ (σ (Handler.parameter l))) (hy : Z.Ready γ (σ (Handler.parameter h))) where
          all : ∀ z → for-tag z
          all = M.either-elim for-tag
            (λ x w → A.deliver ((γ , x) , w) σ lx) (λ y w → Z.deliver ((γ , y) , w) σ hy)

          eliminate : (s : Tm Γ pair) → let z , w = M.sound s γ in
            classifier z × Evaluation fuel q σ (input z w)
              (R (γ , (z , w)) (M.sound (term s ⟨ τ ⟩) η))
          eliminate s = let z , w = M.sound s γ in classify z , all z w

          private
            pair-results : ∀ {i j} {X : Set i} {Y : Set j} → X → Y → X × Y
            pair-results x y = x , y

          checked = λ s → pair-results (fst (eliminate s))
            (B.Presented.result origin R τ η s (Spine.fixed {x = term s ⟨ τ ⟩}) (snd (eliminate s)))

    -- Equivalently, start directly with the two open branch terms
    -- in their specialized contexts. The callbacks are derived and
    -- the same two machine runs apply to the resulting eliminator.
    module FromBranches (x : Tm (Γ ▻ subject a ▻ Tails.L.domain) Tails.L.local)
        (y : Tm (Γ ▻ subject b ▻ Tails.R.domain) Tails.R.local) where
      private
        module FirstArm = L.FromFields x (K.rev K.identity) using (callback; restored)
        module SecondArm = H.FromFields y (K.rev K.identity) using (callback; restored)
      open With FirstArm.callback SecondArm.callback public

      left-body : ∀ ρ → M.sound A.body ρ ≡ M.sound x ρ
      left-body = FirstArm.restored
      right-body : ∀ ρ → M.sound Z.body ρ ≡ M.sound y ρ
      right-body = SecondArm.restored
