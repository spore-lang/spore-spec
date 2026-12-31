{-# OPTIONS --safe --without-K --two-level #-}

-- Reconstruct the *type expression* at a source match. A family can
-- take the subject and any well-typed sequence of its projections.
-- Its application uses the same dependent spine as an ordinary call.
open import Inference.Program.Syntax using (module Language)

module Cartesian.ProgramGoal {Name : Set} (D : Language.Program Name) where

open import Agda.Primitive using (SSetω; Level)
open import Foundation using (ℕ; zero; suc; _+_; _≡_; refl; _,_)
open import Inference.Program.Constructor D using (abstract-name; module T)
import Syntax as K
import Model as M
import Kernel.Spine as S
import Kernel.Pattern as P
open K using (Ctx; Ty; Tm; Sub; _▻_; _[_]; _⟨_⟩; _≈_; _≃_)
open T using (Pattern; _∗_; prior)

private
  variable
    g i j k d e : Level
    Γ : Ctx g
    Δ : Ctx d
    Θ : Ctx e

  -- Abstract the very arguments checked in the extended context.
  -- Their positions, expansions and dependency order cannot change
  -- between the formation judgment and beta reduction.
  record Call (σ : Sub Δ Γ) {Y : Ty Δ j} (r : Tm Δ Y) : SSetω where
    constructor call
    field
      {level} : Level
      {type} : Ty Γ level
      op : Tm Γ type
      spine : S.Spine σ op r
      inputs : S.Inputs spine

    evaluated = S.expand inputs S.fixed
    reduces : S.expression evaluated ≃ r
    reduces = K.then-eq (S.contracts evaluated) (S.beta spine)

data Terminal : ∀ {u l e} {Ξ : Ctx u} {X : Ty Ξ l} {Ψ : Ctx e} → P.Fields Ξ X Ψ → SSetω where
  last : ∀ {u l} {Ξ : Ctx u} {X : Ty Ξ l} → Terminal (P.last {A = X})

module Read {g i d} {Γ : Ctx g} {A : Ty Γ i} {Δ : Ctx d} (h : P.Fields Γ A Δ) where
  Ω = Γ ▻ A

  -- Keep an extra copy of the original subject while opening its
  -- fields. ρ weakens a remaining domain into the family declaration,
  -- σ supplies the arguments already consumed at this particular use.
  initial : Sub Ω Ω
  initial = K.extend K.wk K.top

  eta : ∀ (X : Ty Ω k) → X [ initial ] ≈ X
  eta X = K.chain (K.rev (K.extend-at {B = X} K.wk K.top)) (K.eta-split X)

  private
    module Pair {u v l m} {Ξ : Ctx u} {Υ : Ctx v} {X : Ty Ξ l} {Y : Ty (Ξ ▻ X) m}
        (ρ : Sub Υ Ξ) (σ : Sub Ω Υ) (t : Tm Ω (K.Σ X Y [ ρ ] [ σ ])) where
      both = K.cast (K.chain (K.under (K.sub-Σ ρ) σ) (K.sub-Σ σ)) t
      head = K.fst both
      tail = K.cast (K.extend-at σ head) (K.snd both)

  data Cursor : ∀ {u v l} {Ξ : Ctx u} {Υ : Ctx v} {X : Ty Ξ l} →
      P.Fields Ξ X Δ → ℕ → (ρ : Sub Υ Ξ) (σ : Sub Ω Υ) → Tm Ω (X [ ρ ] [ σ ]) → SSetω where
    start : Cursor h 1 K.wk initial (K.cast (K.rev (eta (A [ K.wk ]))) K.top)
    next : ∀ {u v l m n} {Ξ : Ctx u} {Υ : Ctx v} {X : Ty Ξ l} {Y : Ty (Ξ ▻ X) m}
      {fs : P.Fields (Ξ ▻ X) Y Δ} {ρ : Sub Υ Ξ} {σ : Sub Ω Υ} {t : Tm Ω (K.Σ X Y [ ρ ] [ σ ])} →
      Cursor (P.more fs) n ρ σ t →
      Cursor fs (suc n) (K.lift ρ) (K.extend σ (Pair.head ρ σ t)) (Pair.tail ρ σ t)

  private
    keep : ∀ {u v l n} {Ξ : Ctx u} {Υ : Ctx v} {X : Ty Ξ l}
      {rest : P.Fields Ξ X Δ} {ρ : Sub Υ Ξ} {σ : Sub Ω Υ} {t : Tm Ω (X [ ρ ] [ σ ])} → Cursor rest n ρ σ t → Sub Υ Ω
    keep start = K.ident
    keep (next c) = keep c K.∘ K.wk

    kept : ∀ {u v l n} {Ξ : Ctx u} {Υ : Ctx v} {X : Ty Ξ l}
      {rest : P.Fields Ξ X Δ} {ρ : Sub Υ Ξ} {σ : Sub Ω Υ} {t : Tm Ω (X [ ρ ] [ σ ])} → (c : Cursor rest n ρ σ t) → ∀ γ →
      M.substitute (keep c) (M.substitute σ γ) ≡ γ
    kept start γ = refl
    kept (next c) γ = kept c γ

    opened : ∀ {u v l n} {Ξ : Ctx u} {Υ : Ctx v} {X : Ty Ξ l}
      {rest : P.Fields Ξ X Δ} {ρ : Sub Υ Ξ} {σ : Sub Ω Υ} {t : Tm Ω (X [ ρ ] [ σ ])} → Cursor rest n ρ σ t → ∀ γ →
      M.substitute (P.split rest) (M.substitute ρ (M.substitute σ γ) , M.sound t γ) ≡
      M.substitute (P.split h) γ
    opened start γ = refl
    opened (next c) γ = opened c γ

  -- Conversions change the classifier of a selected term but do not
  -- permit swapping two terms of that classifier.
  data Input : ℕ → ∀ {j} {X : Ty Ω j} → Tm Ω X → SSetω where
    subject : Input 0 K.top
    field′ : ∀ {j n} {X : Ty Δ j} (p : P.Position h n X) →
      Input (suc n) (P.project p ⟨ P.split h ⟩)
    final : ∀ {u v l n} {Ξ : Ctx u} {Υ : Ctx v} {X : Ty Ξ l}
      {rest : P.Fields Ξ X Δ} {ρ : Sub Υ Ξ} {σ : Sub Ω Υ} {t : Tm Ω (X [ ρ ] [ σ ])} → Terminal rest → Cursor rest n ρ σ t → Input n t
    first : ∀ {u v l m n} {Ξ : Ctx u} {Υ : Ctx v} {X : Ty Ξ l} {Y : Ty (Ξ ▻ X) m}
        {fs : P.Fields (Ξ ▻ X) Y Δ} {ρ : Sub Υ Ξ} {σ : Sub Ω Υ}
        {z : Tm Ω (K.Σ X Y [ ρ ] [ σ ])} →
      Cursor (P.more fs) n ρ σ z → Input n (Pair.head ρ σ z)
    convert : ∀ {j n} {X Y : Ty Ω j} {x : Tm Ω X} (eq : X ≈ Y) →
      Input n x → Input n (K.cast eq x)

  data Arguments : Pattern → ∀ {e} {Θ : Ctx e} → Sub Ω Θ → SSetω where
    family : ∀ j → Arguments (abstract-name (4 + j)) K.wk
    give : ∀ {e j p n} {Θ : Ctx e} {B : Ty Θ j} {σ : Sub Ω Θ} {x : Tm Ω (B [ σ ])} →
      Arguments p σ → Input n x → S.Expansion x → Arguments (p ∗ prior n) (K.extend σ x)

  private
    projections : Pattern → ℕ → ℕ → Pattern
    projections p _ zero = p
    projections p n (suc k) = projections (p ∗ prior n) (suc n) k

  record Supplied (p : Pattern) : SSetω where
    constructor supplied
    field
      {level} : Level
      {context} : Ctx level
      {assignment} : Sub Ω context
      arguments : Arguments p assignment
      original : Sub context Ω
      fields : Sub context Δ
      preserves : ∀ γ → M.substitute original (M.substitute assignment γ) ≡ γ
      agrees : ∀ γ → M.substitute fields (M.substitute assignment γ) ≡ M.substitute (P.split h) γ

  private
    collect : ∀ {u v l n p} {Ξ : Ctx u} {Υ : Ctx v} {X : Ty Ξ l}
      {ρ : Sub Υ Ξ} {σ : Sub Ω Υ} {t : Tm Ω (X [ ρ ] [ σ ])} →
      (fs : P.Fields Ξ X Δ) → Cursor fs n ρ σ t → Arguments p σ →
      Supplied (projections p n (P.arity fs))
    collect {ρ = ρ} P.vacant c ps = supplied ps (keep c) ρ (kept c) (opened c)
    collect {ρ = ρ} P.last c ps = supplied (give ps (final last c) S.fixed)
      (keep c K.∘ K.wk) (K.lift ρ) (kept c) (opened c)
    collect (P.more fs) c ps = collect fs (next c) (give ps (first c) S.fixed)

  head : ℕ → Pattern
  head j = abstract-name (4 + j) ∗ prior 0

  with-subject : ∀ j → Arguments (head j) initial
  with-subject j = give (family j) subject S.fixed

  full : ℕ → Pattern
  full j = projections (head j) 1 (P.arity h)

  all : ∀ j → Supplied (full j)
  all j = collect h start (with-subject j)

  private
    close : ∀ {p} {σ : Sub Ω Θ} {B : Ty Θ j} {b : Tm Θ B} {Y : Ty Ω k} {r : Tm Ω Y} →
      Arguments p σ → (s : S.Spine σ b r) → S.Inputs s → Call K.wk r
    close {b = b} (family j) s is = call b s is
    close (give {x = x} ps place a) s is = close ps (S.more x s) (S.push a is)

  -- An arbitrary open kernel family can have any level. Identity
  -- motives use the same two original slots without an external family.
  data Form : Pattern → ∀ {k} → Ty Ω k → SSetω where
    apply : ∀ {k e p} {Θ : Ctx e} {σ : Sub Ω Θ} →
      Arguments p σ → (F : Ty Θ k) → Form p (F [ σ ])
    -- A declaration over just the field telescope can be applied
    -- without passing a separate copy of the subject.
    values : ∀ {k} j (F : Ty Δ k) →
      Form (projections (abstract-name (4 + j)) 1 (P.arity h)) (F [ P.split h ])
    change : ∀ {k p} {C D′ : Ty Ω k} → Form p C → C ≈ D′ → Form p D′
    identity : ∀ {j a b} {X : Ty Ω j} {x y : Tm Ω X} → Input a x → Input b y →
      S.Expansion x → S.Expansion y → Form (abstract-name 2 ∗ prior a ∗ prior b) (K.Id x y)

  -- The unary case uses the original context. The longer case derives
  -- the whole family context from the field telescope, at mixed levels.
  plain : ∀ j (C : Ty Ω k) → Form (head j) C
  plain j C = change (apply (with-subject j) C) (eta C)

  equal : ∀ {l i j} {X : Ty Δ l} (x : P.Position h i X) (y : P.Position h j X) →
    Form (abstract-name 2 ∗ prior (suc i) ∗ prior (suc j))
      (K.Id (P.project x ⟨ P.split h ⟩) (P.project y ⟨ P.split h ⟩))
  equal x y = identity (field′ x) (field′ y) S.fixed S.fixed

  module Full (j : ℕ) where
    open Supplied (all j) public
    instantiate : (F : Ty context k) → Form (full j) (F [ assignment ])
    instantiate F = apply arguments F

  -- A second declaration form binds the subject and then arguments
  -- whose types are read from it, e.g. C(p : Box, a : p.T, b : p.T).
  -- Later arguments may skip, revisit or permute its projections.
  -- Only the contexts are weakened. An input retains its own slot.
  record Chosen (p : Pattern) : SSetω where
    constructor chosen
    field
      {level} : Level
      {context} : Ctx level
      {assignment} : Sub Ω context
      arguments : Arguments p assignment
      retain : Sub context Ω
      cancel : ∀ {l} (X : Ty Ω l) → X [ retain ] [ assignment ] ≈ X

  begin : ∀ j → Chosen (head j)
  begin j = chosen (with-subject j) K.ident (λ X → K.chain (K.under K.identity initial) (eta X))

  module Append {p n} (s : Chosen p) (index : P.Index n (P.arity h)) where
    open Chosen s
    private
      pos = P.Located.position (P.locate h index)
      field-type = P.Located.classifier (P.locate h index) [ P.split h ]
      value = P.project pos ⟨ P.split h ⟩
      drop = cancel field-type
      operand = K.cast (K.rev drop) value
      extended = K.extend assignment operand

    -- The caller can recover the actual projection after every later
    -- substitution even if two positions eventually hold equal values.
    original : K.cast drop operand ≃ value
    original = K.cast-back drop value
    after = λ {e} {Ξ : Ctx e} (τ : Sub Ξ Ω) → K.reindex original τ

    result : Chosen (p ∗ prior (suc n))
    result = chosen (give arguments (convert (K.rev drop) (field′ pos)) S.fixed)
      (retain K.∘ K.wk) (λ X →
        K.chain (K.under (K.rev (K.subst₂ retain K.wk)) extended)
          (K.chain (K.extend-wk assignment operand (X [ retain ])) (cancel X)))

  choose : ∀ {p} (s : Chosen p) (F : Ty (Chosen.context s) k) → Form p (F [ Chosen.assignment s ])
  choose s F = apply (Chosen.arguments s) F

  private
    -- After the arguments have been supplied, decoding the returned
    -- code is the same conversion for every presentation of a family.
    decode : ∀ (σ : Sub Ω Θ) (F : Ty Θ k) {u : Tm Ω (K.U k [ σ ])} →
      u ≃ K.code F ⟨ σ ⟩ → S.TypeExpansion (F [ σ ])
    decode σ F {u} p = S.expands-type (K.El (K.cast (K.sub-U σ) u))
      (K.chain (K.El-cong (K.cast-cong (K.sub-U σ) p))
        (K.chain (K.rev (K.sub-El σ (K.code F))) (K.under K.decode σ)))

  check : ∀ {p} {C : Ty Ω k} → Form p C → S.TypeExpansion C
  check (apply {σ = σ} args F) =
    let module R = Call (close args (S.done {b = K.code F}) S.finish)
    in decode σ F R.reduces
  check (values j F) = decode (P.split h) F
    (K.reindex (P.invoke-β h (K.code F) {f = P.curry h (K.code F)} K.equal) (P.split h))
  check (change f p) = S.expands-type (S.TypeExpansion.formation (check f)) (K.chain (S.TypeExpansion.converts (check f)) p)
  check (identity a b x y) = S.expands-type (K.Id (S.expression x) (S.expression y))
    (K.Id-cong (S.contracts x) (S.contracts y))

  -- The original result expression can be restored at every caller,
  -- including an unreduced scrutinee and a later reindexing.
  module Return {p} {k} {C : Ty Ω k} (f : Form p C)
      {e} {Θ : Ctx e} (τ : Sub Θ Γ) (s : Tm Γ A)
      {body : Tm Θ (C [ K.single s ] [ τ ])} (step : S.Expansion body) where
    open S.TypeExpansion (check f)
    target = formation [ K.single s ] [ τ ]
    agrees = K.under (K.under converts (K.single s)) τ
    written : Tm Θ target
    written = K.cast (K.rev agrees) (S.expression step)

    conversion : K.cast agrees written ≃ body
    conversion = K.then-eq (K.cast-back agrees (S.expression step)) (S.contracts step)
    sound = M.computation conversion
