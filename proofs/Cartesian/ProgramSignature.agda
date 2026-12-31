{-# OPTIONS --safe --without-K --two-level #-}

-- Read the field signatures of the open programs into the kernel.
-- A prior index is absolute in the declaration. The variables below
-- instead count weakenings from the most recent binder. Both the
-- printed signature and the kernel type are synthesized by each rule.
open import Inference.Program.Syntax using (module Language)

module Cartesian.ProgramSignature {Name : Set} (D : Language.Program Name) where

open import Foundation using (ℕ; zero; suc; _≡_; refl; cong; []; _∷_; lzero; lsuc; _⊔_)
import Foundation as F
open import Agda.Primitive using (SSetω; Level)
open import Syntax using (Ctx; Ty; Tm; _▻_; _≈_; wk; lift; _[_]; _⟨_⟩; top; single;
  Π; app; U; El; Id; cast; chain; under; sub-U; sub-Π)
import Kernel.Pattern as P
import Syntax as K
open import Inference.Program.Motive D using (abstract-name; unit-type; bool-type; module T)
open T using (Pattern; prior; _∗_)

private
  variable
    g i d : Level
    Γ : Ctx g
    Δ : Ctx d
    A : Ty Γ i
    n m j : ℕ
    p : Pattern
    ps : F.List Pattern

-- A rigid family in the outer signature can depend on exactly the
-- prefix preceding its first occurrence. Weakening preserves that same
-- family and does not apply it to the newly introduced argument.
applied : ℕ → ℕ → Pattern
applied j zero = abstract-name (4 F.+ j)
applied j (suc n) = applied j n ∗ prior n

data Variable : ℕ → ℕ → ∀ {g i} {Γ : Ctx g} {A : Ty Γ i} → Tm Γ A → SSetω where
  newest : Variable (suc n) n (top {A = A})
  older : ∀ {l} {B : Ty Γ l} {x : Tm Γ A} → Variable n j x →
    Variable (suc n) j (x ⟨ wk {A = B} ⟩)

private
  U₀ : {Γ : Ctx g} → Ty Γ (lsuc lzero)
  U₀ = U lzero
  Family : {Γ : Ctx g} → Ty Γ i → Ty Γ (i ⊔ lsuc lzero)
  Family A = Π A (U lzero)

-- In particular a family field can itself have a proof as its domain.
-- The result of looking up an older function needs the ordinary Pi
-- substitution rule, including its lifted codomain.
data Operator : ℕ → ℕ → ∀ {g i} {Γ : Ctx g} → Ty Γ i → SSetω where
  recent : Operator (suc n) n (A [ wk {A = Family A} ])
  earlier : ∀ {l} {B : Ty Γ l} → Operator n j A →
    Operator (suc n) j (A [ wk {A = B} ])

private
  record Action {g i} {Γ : Ctx g} (A : Ty Γ i) : SSetω where
    constructor act
    field
      codomain : Ty (Γ ▻ A) (lsuc lzero)
      code : Tm Γ (Π A codomain)
      returns : codomain ≈ U₀

  read : Operator n j A → Action A
  read recent = act _ (cast (sub-Π wk) top) (sub-U (lift wk))
  read (earlier f) with read f
  ... | act B u p = act _ (cast (sub-Π wk) (u ⟨ wk ⟩)) (chain (under p (lift wk)) (sub-U (lift wk)))

  at-variable : Operator n j A → Tm Γ A → Ty Γ lzero
  at-variable f x with read f
  ... | act B u p = El (cast (chain (under p (single x)) (sub-U (single x))) (app u x))

data Field : ℕ → Pattern → ∀ {g i} {Γ : Ctx g} → Ty Γ i → SSetω where
  parameter : (j : ℕ) (A : Ty Γ i) → Field n (applied j n) A
  unit : Field n (T.rigid unit-type) (K.Unit {Γ = Γ})
  boolean : Field n (T.rigid bool-type) (K.Bool {Γ = Γ})
  convert : {B : Ty Γ i} → Field n p A → A ≈ B → Field n p B
  weaken : ∀ {l} {B : Ty Γ l} → Field n p A → Field (suc n) p (A [ wk {A = B} ])
  universe : Field n (abstract-name 0) (U {Γ = Γ} lzero)
  decode : Field (suc n) (prior n) (El (cast (sub-U wk) (top {Γ = Γ} {A = U₀})))
  family : Field n p A → Field n (abstract-name 1 ∗ p ∗ abstract-name 0) (Family A)
  identity : {x y : Tm Γ A} → Variable n j x → Variable n m y →
    Field n (abstract-name 2 ∗ prior j ∗ prior m) (Id x y)
  apply : {x : Tm Γ A} → (f : Operator n j A) → Variable n m x →
    Field n (prior j ∗ prior m) (at-variable f x)

-- A branch can retain a prefix and then read a different sequence of
-- fields. Compose its weakenings without losing the original binder
-- in the signature. These are derived rules for Field.
held : Field n p A → Field n p (A [ K.ident ])
held f = convert f (K.rev K.identity)

compose : ∀ {l} {Ξ : Ctx l} {σ : K.Sub Δ Γ} {τ : K.Sub Ξ Δ} →
  Field n p (A [ σ ] [ τ ]) → Field n p (A [ σ K.∘ τ ])
compose {σ = σ} {τ} f = convert f (K.subst₂ σ τ)

advance : ∀ {l} {B : Ty Δ l} {σ : K.Sub Δ Γ} →
  Field n p (A [ σ ]) → Field (suc n) p (A [ σ K.∘ wk {A = B} ])
advance f = compose (weaken f)

-- Refer to the classifier at an intermediate prefix without printing
-- another copy of its derivation as a separate kernel type.
classifier : {A : Ty Γ i} → (n : ℕ) → Field n p A → Ty Γ i
classifier {A = A} _ _ = A

data Signature : ℕ → F.List Pattern → ∀ {g i d} {Γ : Ctx g} {A : Ty Γ i} {Δ : Ctx d} →
    P.Fields Γ A Δ → SSetω where
  empty : Signature n [] (P.vacant {Γ = Γ})
  last : Field n p A → Signature n (p ∷ []) (P.last {A = A})
  more : ∀ {l} {B : Ty (Γ ▻ A) l} {h : P.Fields (Γ ▻ A) B Δ} →
    Field n p A → Signature (suc n) ps h → Signature n (p ∷ ps) (P.more h)

size : {h : P.Fields Γ A Δ} → Signature n ps h → P.arity h ≡ F.length ps
size empty = refl
size (last _) = refl
size (more _ rest) = cong suc (size rest)

position : {h : P.Fields Γ A Δ} → Signature n ps h →
  P.Index j (F.length ps) → P.Index j (P.arity h)
position empty ()
position (last _) p = p
position (more _ _) P.here = P.here
position (more _ rest) (P.skip x) = P.skip (position rest x)

-- Keep the inferred context, its subject and their derivation together.
-- A client need not expand every preceding weakening just to refer to
-- the telescope or to select a position in it.
record Layout {g} (Γ : Ctx g) (ts : F.List Pattern) : SSetω where
  field
    level height : Level
    subject : Ty Γ level
    opened : Ctx height
    telescope : P.Fields Γ subject opened
    signature : Signature 0 ts telescope

layout : {h : P.Fields Γ A Δ} → Signature 0 ps h → Layout Γ ps
layout {h = h} e = record { level = _ ; height = _ ; subject = _ ; opened = _ ; telescope = h ; signature = e }
