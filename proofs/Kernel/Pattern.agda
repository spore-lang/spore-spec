{-# OPTIONS --safe --without-K --two-level #-}

-- A pattern opens a dependent telescope in declaration order. Source
-- binders can subsequently name its projections in a different order.
module Kernel.Pattern where

open import Syntax
open import Agda.Primitive using (SSetω)
import Foundation as F
import Model as M
import Kernel.Spine as S

-- No uniform level or closedness requirement on the fields. Each tail
-- lives in the context extended by its head, including type-valued heads.
data Fields : ∀ {g i d} (Γ : Ctx g) → Ty Γ i → Ctx d → SSetω where
  vacant : Fields Γ Unit Γ
  last : Fields Γ A (Γ ▻ A)
  more : Fields (Γ ▻ A) B Δ → Fields Γ (Σ A B) Δ

pack : Fields Γ A Δ → Sub Δ (Γ ▻ A)
pack vacant = single unit
pack last = ident
pack (more {A = A} {B = B} h) = at-pair A B ∘ pack h

split : Fields Γ A Δ → Sub (Γ ▻ A) Δ
split vacant = wk
split last = ident
split (more {A = A} {B = B} h) = split h ∘ unpair A B

drop : Fields Γ A Δ → Sub Δ Γ
drop vacant = ident
drop last = wk
drop (more h) = wk ∘ drop h

arity : Fields Γ A Δ → F.ℕ
arity vacant = 0
arity last = 1
arity (more h) = F.suc (arity h)

-- A positional variable carries the exact weakened field type. Never
-- identify slots by equality of these types.
data Position : ∀ {g i d j} {Γ : Ctx g} {A : Ty Γ i} {Δ : Ctx d} →
    Fields Γ A Δ → F.ℕ → Ty Δ j → SSetω where
  sole : Position (last {A = A}) 0 (A [ wk ])
  first : (h : Fields (Γ ▻ A) B Δ) → Position (more h) 0 (A [ wk ] [ drop h ])
  later : ∀ {n} {h : Fields (Γ ▻ A) B Δ} {D : Ty Δ j} →
    Position h n D → Position (more h) (F.suc n) D

project : ∀ {n} {h : Fields Γ A Δ} {D : Ty Δ j} → Position h n D → Tm Δ D
project sole = top
project (first h) = top ⟨ drop h ⟩
project (later p) = project p

-- When one slot is itself the classifier of another, read it through
-- exactly the weakenings that formed the dependent field. This uses
-- no injectivity assumption on the machine encoding of a universe.
data Decodes : ∀ {g i k} {Γ : Ctx g} {A : Ty Γ i} → Tm Γ A → Ty Γ k → SSetω where
  newest : Decodes (top {Γ = Γ} {A = U k}) (El (cast (sub-U wk) top))
  earlier : {D : Ty Γ k} {x : Tm Γ A} → Decodes x D → (σ : Sub Δ Γ) → Decodes (x ⟨ σ ⟩) (D [ σ ])
  compose : {x : Tm Γ A} {D : Ty Θ k} {σ : Sub Δ Γ} {τ : Sub Θ Δ} →
    Decodes (x ⟨ σ ⟩ ⟨ τ ⟩) D → Decodes (x ⟨ σ ∘ τ ⟩) D

as-code : {D : Ty Γ k} {x : Tm Γ A} → Decodes x D → ∀ γ → Set k → M.interpret A γ
as-code newest γ X = X
as-code (earlier p σ) γ X = as-code p (M.substitute σ γ) X
as-code (compose p) γ X = as-code p γ X

decoded : {D : Ty Γ k} {x : Tm Γ A} (p : Decodes x D) → ∀ γ →
  as-code p γ (M.interpret D γ) F.≡ M.sound x γ
decoded newest γ = F.refl
decoded (earlier p σ) γ = decoded p (M.substitute σ γ)
decoded (compose p) γ = decoded p γ

-- Resolving an in-bounds source position synthesizes the universe,
-- the classifier and the variable together.
record Located {g i d} {Γ : Ctx g} {A : Ty Γ i} {Δ : Ctx d}
    (h : Fields Γ A Δ) (n : F.ℕ) : SSetω where
  constructor located
  field
    level : Level
    classifier : Ty Δ level
    position : Position h n classifier

-- This is a syntactic index. The kernel is in the strict layer and
-- never inspects a fibrant natural to manufacture syntax.
data Index : F.ℕ → F.ℕ → SSetω where
  here : ∀ {m} → Index 0 (F.suc m)
  skip : ∀ {n m} → Index n m → Index (F.suc n) (F.suc m)

locate : (h : Fields Γ A Δ) {n : F.ℕ} → Index n (arity h) → Located h n
locate vacant ()
locate last here = located _ _ sole
locate last (skip ())
locate (more h) here = located _ _ (first h)
locate (more h) (skip p) with locate h p
... | located i C q = located i C (later q)

-- Inverting a projection type does not require guessing a motive.
reopen : (h : Fields Γ A Δ) (D : Ty Δ k) → D [ split h ] [ pack h ] ≈ D
reopen vacant D = cancel unit D
reopen last D = chain identity identity
reopen (more {A = A} {B = B} h) D =
  let p = at-pair A B
      u = unpair A B
  in chain (under (rev (subst₂ (split h) u)) (p ∘ pack h))
      (chain (rev (subst₂ p (pack h)))
        (chain (under (sub-fields (D [ split h ])) (pack h)) (reopen h D)))

-- A callback takes the same fields in declaration order, each at a
-- domain which can mention all previous arguments.
arrows : {A : Ty Γ i} → Fields Γ A Δ → Ty Δ k → Ty Γ (i ⊔ k)
arrows vacant D = D
arrows last D = Π _ D
arrows (more h) D = Π _ (arrows h D)

invoke : (h : Fields Γ A Δ) {D : Ty Δ k} → Tm Γ (arrows h D) → Tm Δ D
invoke vacant f = f
invoke last f = apply-top f
invoke (more h) f = invoke h (apply-top f)

-- A field context gives the corresponding callback without requiring
-- the source to provide one. Applying it recovers the branch at its
-- original type, before or after substituting for any free variables.
curry : (h : Fields Γ A Δ) {D : Ty Δ k} → Tm Δ D → Tm Γ (arrows h D)
curry vacant b = b
curry last b = lam b
curry (more h) b = lam (curry h b)

invoke-β : (h : Fields Γ A Δ) {D : Ty Δ k} (b : Tm Δ D) {f : Tm Γ (arrows h D)} →
  f ≃ curry h b → invoke h {D = D} f ≃ b
invoke-β vacant b p = p
invoke-β last b p = then-eq (apply-top-cong p) (β-apply-top b)
invoke-β (more h) b p = invoke-β h b (then-eq (apply-top-cong p) (β-apply-top (curry h b)))

-- A pointwise comparison at the ambient parameters suffices. There is
-- no need to identify the two functions by an extensionality rule.
invoke-at : (h : Fields Γ A Δ) {D : Ty Δ k} (f u : Tm Γ (arrows h D)) (δ : M.Env Δ) →
  M.sound f (M.substitute (drop h) δ) F.≡ M.sound u (M.substitute (drop h) δ) →
  M.sound (invoke h {D = D} f) δ F.≡ M.sound (invoke h {D = D} u) δ
invoke-at vacant f u δ p = p
invoke-at last f u δ p = F.cong (λ g → g (F.snd δ)) p
invoke-at (more h) {D} f u δ p = invoke-at h {D} (apply-top f) (apply-top u) δ
  (F.cong (λ g → g (F.snd (M.substitute (drop h) δ))) p)

-- The unpair substitution is precisely the two projections, including
-- the change of fibre needed for snd. It asserts no equality of values.
projections : {A : Ty Γ i} {B : Ty (Γ ▻ A) j} →
  Sub Θ (Γ ▻ Σ A B) → Sub Θ (Γ ▻ A ▻ B)
projections σ =
  let π = wk ∘ σ
      p = cast (sub-Σ π) (cast (subst₂ wk σ) (top ⟨ σ ⟩))
  in extend (extend π (fst p)) (cast (extend-at π (fst p)) (snd p))

projected : (σ : Sub Θ (Γ ▻ Σ A B)) →
  M.substitute (unpair A B ∘ σ) F.≡ M.substitute (projections σ)
projected σ = F.refl

paired : (a : Tm Γ A) (b : Tm Γ (B [ single a ])) →
  M.substitute (at-pair A B ∘ extend (single a) b) F.≡
  M.substitute (single (pair {B = B} a b))
paired a b = F.refl

-- Reassociate under the next field before using the induction
-- hypothesis. C may refer to the whole subject, including proof slots.
restore : (h : Fields Γ A Δ) (C : Ty (Γ ▻ A) k) → C [ pack h ] [ split h ] ≈ C
restore vacant C = unit-split C
restore last C = chain identity identity
restore (more {A = A} {B = B} h) C =
  let p = at-pair A B
      u = unpair A B
  in chain (under (rev (subst₂ p (pack h))) (split h ∘ u))
      (chain (rev (subst₂ (split h) u))
        (chain (under (restore h (C [ p ])) u) (sub-pair C)))

open-body : (h : Fields Γ A Δ) (C : Ty (Γ ▻ A) k) →
  Tm Δ (C [ pack h ]) → Tm (Γ ▻ A) C
open-body vacant C b = cast (unit-split C) (b ⟨ wk ⟩)
open-body last C b = cast identity b
open-body (more {A = A} {B = B} h) C b =
  let p = at-pair A B
      inner = open-body h (C [ p ]) (cast (rev (subst₂ p (pack h))) b)
  in cast (sub-pair C) (inner ⟨ unpair A B ⟩)

-- The original field values, including any equality proofs, survive.
-- This is equality of the result in the actual fibre, not just equality
-- of types after recovering the outer caller.
compute : (h : Fields Γ A Δ) (C : Ty (Γ ▻ A) k)
  (b : Tm Δ (C [ pack h ])) (δ : M.Env Δ) →
  M.sound (open-body h C b) (M.substitute (pack h) δ) F.≡ M.sound b δ
compute vacant C b δ = F.refl
compute last C b δ = F.refl
compute (more {A = A} {B = B} h) C b δ =
  let p = at-pair A B
  in compute h (C [ p ]) (cast (rev (subst₂ p (pack h))) b) δ

recovers : (h : Fields Γ A Δ) (δ : M.Env Δ) →
  M.substitute (split h) (M.substitute (pack h) δ) F.≡ δ
recovers vacant δ = F.refl
recovers last δ = F.refl
recovers (more h) δ = recovers h δ

rebuilds : (h : Fields Γ A Δ) (ρ : M.Env (Γ ▻ A)) →
  M.substitute (pack h) (M.substitute (split h) ρ) F.≡ ρ
rebuilds vacant ρ = F.refl
rebuilds last ρ = F.refl
rebuilds (more {A = A} {B = B} h) ρ =
  F.cong (M.substitute (at-pair A B)) (rebuilds h (M.substitute (unpair A B) ρ))

-- Supplying a payload does not change the surrounding parameter
-- assignment. A client only needs to realize the callback there.
outer : (h : Fields Γ A Δ) (ρ : M.Env (Γ ▻ A)) →
  M.substitute (drop h) (M.substitute (split h) ρ) F.≡ F.fst ρ
outer vacant ρ = F.refl
outer last ρ = F.refl
outer (more {A = A} {B = B} h) ρ =
  F.cong F.fst (outer h (M.substitute (unpair A B) ρ))

-- Use the same open application and conversion derivations as ordinary
-- dependent calls. In particular an unreduced scrutinee changes C first.
module Instantiate {g i k} {Γ : Ctx g} {A : Ty Γ i}
    (C : Ty (Γ ▻ A) k) (body : Tm (Γ ▻ A) C) where
  result : (s : Tm Γ A) → Tm Γ (C [ single s ])
  result s = body ⟨ single s ⟩

  check : {s : Tm Γ A} → S.Expansion s → S.Expansion (result s)
  check {s} e with S.argument (S.fixed {x = lam body}) e
  ... | S.expands t q = S.expands t (then-eq q (β-app body s))

  module Apply {e} {Ω : Ctx e} (σ : Sub Ω Γ) {s : Tm Γ A} (x : S.Expansion s) where
    actual = S.expression (check x) ⟨ σ ⟩
    expected = result s ⟨ σ ⟩
    agrees : actual ≃ expected
    agrees = reindex (S.contracts (check x)) σ

    sound : M.sound actual F.≡ M.sound expected
    sound = M.computation agrees

module Project {g i d k n} {Γ : Ctx g} {A : Ty Γ i} {Δ : Ctx d}
    {h : Fields Γ A Δ} {D : Ty Δ k} (p : Position h n D) where
  motive = D [ split h ]
  local-type : D ≈ motive [ pack h ]
  local-type = rev (reopen h D)
  open Instantiate motive (project p ⟨ split h ⟩) public

module Eliminate {g i d k} {Γ : Ctx g} {A : Ty Γ i} {Δ : Ctx d}
    (h : Fields Γ A Δ) (C : Ty (Γ ▻ A) k)
    {D : Ty Δ k} (b : Tm Δ D) (p : D ≈ C [ pack h ]) where
  local-type : D [ split h ] ≈ C
  local-type = chain (under p (split h)) (restore h C)

  body = open-body h C (cast p b)
  on-fields = compute h C (cast p b)
  callback = curry h (cast p b)
  callback-β = invoke-β h (cast p b) equal
  open Instantiate C body public

  -- The selected body is also defined at a neutral subject in the
  -- model. Recover its whole fibre, including non-discrete fields.
  at-environment : ∀ ρ →
    let δ = M.substitute (split h) ρ
    in M.sound body ρ F.≡
       F.subst (M.interpret C) (rebuilds h ρ) (M.sound (cast p b) δ)
  at-environment ρ =
    let δ = M.substitute (split h) ρ
        r = rebuilds h ρ
    in F.trans (F.sym (natural _ _ r)) (F.cong (F.subst (M.interpret C) r) (on-fields δ))
    where
    natural : ∀ v w (e : v F.≡ w) →
      F.subst (M.interpret C) e (M.sound body v) F.≡ M.sound body w
    natural _ _ F.refl = F.refl

  module After {e} {Ω : Ctx e} (σ : Sub Ω Γ) {s : Tm Γ A} (x : S.Expansion s) where
    open Apply σ x public

    branch : ∀ η →
      let ρ = M.substitute (single s ∘ σ) η
          δ = M.substitute (split h) ρ
      in M.sound actual η F.≡
         F.subst (M.interpret C) (rebuilds h ρ) (M.sound (cast p b) δ)
    branch η = F.trans (F.cong (λ f → f η) sound) (at-environment (M.substitute (single s ∘ σ) η))
