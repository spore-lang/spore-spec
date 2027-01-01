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

-- Read the selected universe variable through the exact same
-- weakenings. Decoding this term recovers the original field family.
read-code : {x : Tm Γ A} {D : Ty Γ k} → Decodes x D → Tm Γ (U k)
read-code newest = cast (sub-U wk) top
read-code (earlier p σ) = cast (sub-U σ) (read-code p ⟨ σ ⟩)
read-code (compose p) = read-code p

classifies : {x : Tm Γ A} {D : Ty Γ k} (p : Decodes x D) → D ≈ El (read-code p)
classifies newest = same
classifies (earlier p σ) = chain (under (classifies p) σ) (sub-El σ (read-code p))
classifies (compose p) = classifies p

read-back : {x : Tm Γ A} {D : Ty Γ k} (p : Decodes x D) → ∀ γ →
  as-code p γ (M.sound (read-code p) γ) F.≡ M.sound x γ
read-back newest γ = F.refl
read-back (earlier p σ) γ = read-back p (M.substitute σ γ)
read-back (compose p) γ = read-back p γ

decoded : {D : Ty Γ k} {x : Tm Γ A} (p : Decodes x D) → ∀ γ →
  as-code p γ (M.interpret D γ) F.≡ M.sound x γ
decoded p γ = F.trans (F.cong (λ f → as-code p γ (f γ)) (M.conversion (classifies p))) (read-back p γ)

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

-- A result family may receive just a prefix of the fields before
-- reading some later fields repeatedly or in a different order. Track
-- the context after that prefix, not just the number of arguments.
data Prefix : ∀ {g i d e} {Γ : Ctx g} {A : Ty Γ i} {Δ : Ctx d} {Ξ : Ctx e} →
    Fields Γ A Δ → F.ℕ → Sub Δ Ξ → SSetω where
  stop : (h : Fields Γ A Δ) → Prefix h 0 (drop h)
  finish : Prefix (last {A = A}) 1 ident
  take : ∀ {n e} {Ξ : Ctx e} {π : Sub Δ Ξ} {h : Fields (Γ ▻ A) B Δ} →
    Prefix h n π → Prefix (more h) (F.suc n) π

complete : (h : Fields Γ A Δ) → Prefix h (arity h) ident
complete vacant = stop vacant
complete last = finish
complete (more h) = take (complete h)

record Group {g e} (Γ : Ctx g) (Ξ : Ctx e) : SSetω where
  constructor group
  field
    {level} : Level
    {type} : Ty Γ level
    telescope : Fields Γ type Ξ

opening : ∀ {e n} {Ξ : Ctx e} {π : Sub Δ Ξ} {h : Fields Γ A Δ} → Prefix h n π → Group Γ Ξ
opening (stop _) = group vacant
opening finish = group last
opening (take h) = group (more (Group.telescope (opening h)))

-- Dropping the complete telescope agrees with forgetting the
-- remaining suffix and then forgetting just the supplied prefix.
forget : ∀ {e n} {Ξ : Ctx e} {π : Sub Δ Ξ} {h : Fields Γ A Δ} →
  (ps : Prefix h n π) (X : Ty Γ j) → X [ drop h ] ≈ X [ drop (Group.telescope (opening ps)) ] [ π ]
forget (stop h) X = under (rev identity) (drop h)
forget finish X = rev identity
forget (take {π = π} {h = h} ps) X =
  chain (rev (subst₂ wk (drop h)))
    (chain (forget ps (X [ wk ])) (under (subst₂ wk (drop (Group.telescope (opening ps)))) π))

-- A position can be read once its classifier comes from the supplied
-- context. In particular a skipped dependency cannot be invented.
record Available {g i d e j} {Γ : Ctx g} {A : Ty Γ i} {Δ : Ctx d} {Ξ : Ctx e}
    (h : Fields Γ A Δ) (n : F.ℕ) (π : Sub Δ Ξ) (Y : Ty Ξ j) : SSetω where
  constructor available
  field
    {classifier} : Ty Δ j
    at-slot : Position h n classifier
    agrees : classifier ≈ Y [ π ]

module Select where
  sole′ : Available (last {A = A}) 0 wk A
  sole′ = available sole same

  first′ : ∀ {h : Fields (Γ ▻ A) B Δ} → Available (more h) 0 (wk ∘ drop h) A
  first′ {h = h} = available (first h) (subst₂ wk (drop h))

  keep : ∀ {e n} {Ξ : Ctx e} {π : Sub Δ Ξ} {h : Fields (Γ ▻ A) B Δ} {Y : Ty Ξ j} →
    Available h n π Y → Available (more h) (F.suc n) π Y
  keep (available p e) = available (later p) e

  omit : ∀ {e n l} {Ξ : Ctx e} {X : Ty Ξ l} {π : Sub Δ (Ξ ▻ X)} {h : Fields (Γ ▻ A) B Δ} {Y : Ty Ξ j} →
    Available h n π (Y [ wk ]) → Available (more h) (F.suc n) (wk ∘ π) Y
  omit {π = π} (available p e) = available (later p) (chain e (subst₂ wk π))

  -- A field supplied in the prefix may be supplied again.
  again : ∀ {e n} {Ξ : Ctx e} {π : Sub Δ Ξ} {h : Fields (Γ ▻ A) B Δ} →
    (ps : Prefix h n π) →
    Available (more h) 0 π (A [ wk ] [ drop (Group.telescope (opening ps)) ])
  again {h = h} ps = available (first h) (forget ps (_ [ wk ]))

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

-- A tuple expression supplies checked components. Each conversion
-- uses the preceding values after conversion, even when one of the
-- outer parameters was determined by a later component.
data Components {e} {Ξ : Ctx e} : ∀ {g i d} {Γ : Ctx g} {A : Ty Γ i} {Δ : Ctx d} →
    Fields Γ A Δ → Sub Ξ Γ → Sub Ξ Δ → SSetω where
  empty : {σ : Sub Ξ Γ} → Components vacant σ σ
  final : {σ : Sub Ξ Γ} {X : Ty Ξ i} (x : Tm Ξ X) (p : X ≈ A [ σ ]) →
    Components (last {A = A}) σ (extend σ (cast p x))
  next : {σ : Sub Ξ Γ} {δ : Sub Ξ Δ} {X : Ty Ξ i} {h : Fields (Γ ▻ A) B Δ} →
    (x : Tm Ξ X) (p : X ≈ A [ σ ]) → Components h (extend σ (cast p x)) δ →
    Components (more h) σ δ

module Literal where
  term : {h : Fields Γ A Δ} {σ : Sub Θ Γ} {δ : Sub Θ Δ} → Components h σ δ → Tm Θ (A [ σ ])
  term (empty {σ = σ}) = cast (rev (sub-Unit σ)) unit
  term (final x p) = cast p x
  term (next {σ = σ} x p ys) = cast (rev (sub-Σ σ))
    (pair (cast p x) (cast (rev (extend-at σ (cast p x))) (term ys)))

  packed : {h : Fields Γ A Δ} {σ : Sub Θ Γ} {δ : Sub Θ Δ} →
    (xs : Components h σ δ) → ∀ η →
    M.substitute (pack h ∘ δ) η F.≡ M.substitute (extend σ (term xs)) η
  packed empty η = F.refl
  packed (final _ _) η = F.refl
  packed (next {A = A} {B = B} _ _ ys) η = F.cong (M.substitute (at-pair A B)) (packed ys η)

  opened : {h : Fields Γ A Δ} {σ : Sub Θ Γ} {δ : Sub Θ Δ} →
    (xs : Components h σ δ) → ∀ η →
    M.substitute (split h ∘ extend σ (term xs)) η F.≡ M.substitute δ η
  opened {h = h} {δ = δ} xs η = F.trans (F.cong (M.substitute (split h)) (F.sym (packed xs η)))
    (recovers h (M.substitute δ η))

  -- The very same values instantiate the callback, including the types
  -- of its later parameters. Its reduction is ordinary spine reduction.
  spine : {h : Fields Γ A Δ} {σ : Sub Θ Γ} {δ : Sub Θ Δ} →
    {D : Ty Δ k} → Components h σ δ → (b : Tm Δ D) → S.Spine σ (curry h b) (b ⟨ δ ⟩)
  spine empty b = S.done
  spine (final x p) b = S.more (cast p x) S.done
  spine (next x p ys) b = S.more (cast p x) (spine ys b)

  -- A head may be known only in the model, for instance after a
  -- transport on a computed index. Apply the same typed spine to it.
  -- Each further operand is checked after substituting the previous one.
  applied : {h : Fields Γ A Δ} {σ : Sub Θ Γ} {δ : Sub Θ Δ} {D : Ty Δ k} →
    Components h σ δ → (η : M.Env Θ) →
    M.interpret (arrows h D) (M.substitute σ η) → M.interpret D (M.substitute δ η)
  applied empty η f = f
  applied (final x p) η f = f (M.sound (cast p x) η)
  applied {D = D} (next x p xs) η f = applied {D = D} xs η (f (M.sound (cast p x) η))

  applies : {h : Fields Γ A Δ} {σ : Sub Θ Γ} {δ : Sub Θ Δ} {D : Ty Δ k}
    (xs : Components h σ δ) (b : Tm Δ D) (u : Tm Θ (arrows h D [ σ ])) (η : M.Env Θ) →
    M.sound (S.apply (spine xs b) u) η F.≡ applied {D = D} xs η (M.sound u η)
  applies empty b u η = F.refl
  applies (final x p) b u η = F.refl
  applies (next {σ = σ} x p xs) b u η = applies xs b
    (cast (extend-at σ (cast p x)) (app (cast (sub-Π σ) u) (cast p x))) η

  at-function : {h : Fields Γ A Δ} {σ : Sub Θ Γ} {δ : Sub Θ Δ} {D : Ty Δ k}
    (xs : Components h σ δ) (f : Tm Γ (arrows h D)) (η : M.Env Θ) →
    applied {D = D} xs η (M.sound f (M.substitute σ η)) F.≡ M.sound (invoke h {D = D} f) (M.substitute δ η)
  at-function empty f η = F.refl
  at-function (final x p) f η = F.refl
  at-function {D = D} (next x p xs) f η = at-function {D = D} xs (apply-top f) η

  -- Relate a partially applied head to its written function pointwise.
  -- The evaluation of the argument spine needs no function extensionality.
  module Supplied {g i d e k} {Γ : Ctx g} {A : Ty Γ i} {Δ : Ctx d} {Ξ : Ctx e}
      {h : Fields Γ A Δ} {σ : Sub Ξ Γ} {δ : Sub Ξ Δ} {D : Ty Δ k}
      (xs : Components h σ δ) (f : Tm Γ (arrows h D)) (u : Tm Ξ (arrows h D [ σ ])) where
    body = invoke h {D = D} f
    arguments = spine xs body

    call : Tm Ξ (D [ δ ])
    call = S.apply arguments u

    module After {l} {Ω : Ctx l} (τ : Sub Ω Ξ) (η : M.Env Ω) where
      private
        γ = M.substitute τ η
        feed = applied {D = D} xs γ

      resume : ∀ {v} → v F.≡ M.sound (u ⟨ τ ⟩) η → feed v F.≡ M.sound (call ⟨ τ ⟩) η
      resume p = F.trans (F.cong feed p) (F.sym (applies xs body u γ))

      computes : M.sound (u ⟨ τ ⟩) η F.≡ M.sound f (M.substitute σ γ) →
        M.sound (call ⟨ τ ⟩) η F.≡ M.sound body (M.substitute δ γ)
      computes p = F.trans (applies xs body u γ)
        (F.trans (F.cong feed p) (at-function {D = D} xs f γ))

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
  at-fields : ∀ δ ρ (e : M.substitute (pack h) δ F.≡ ρ) →
    M.sound body ρ F.≡ F.subst (M.interpret C) e (M.sound (cast p b) δ)
  at-fields δ _ F.refl = on-fields δ

  at-environment : ∀ ρ →
    let δ = M.substitute (split h) ρ
    in M.sound body ρ F.≡
       F.subst (M.interpret C) (rebuilds h ρ) (M.sound (cast p b) δ)
  at-environment ρ = at-fields (M.substitute (split h) ρ) ρ (rebuilds h ρ)

  -- Compare evaluating a match on the literal with feeding its cached
  -- components straight to the callback. Transport the dependent result
  -- along the actual reconstruction, with no uniqueness of proofs.
  module Supplied {e} {Ξ : Ctx e} {σ : Sub Ξ Γ} {δ : Sub Ξ Δ}
      (xs : Components h σ δ) where
    inputs = Literal.spine xs (cast p b)
    direct = S.apply inputs (callback ⟨ σ ⟩)
    direct-β : direct ≃ (cast p b ⟨ δ ⟩)
    direct-β = S.beta inputs

    placed = extend σ (Literal.term xs)
    actual = body ⟨ placed ⟩
    agrees : ∀ η → M.sound actual η F.≡
      F.subst (M.interpret C) (Literal.packed xs η) (M.sound direct η)
    agrees η =
      let e = Literal.packed xs η
      in F.trans (at-fields (M.substitute δ η) (M.substitute placed η) e)
        (F.cong (F.subst (M.interpret C) e) (F.sym (F.cong (λ f → f η) (M.computation direct-β))))

  module After {e} {Ω : Ctx e} (σ : Sub Ω Γ) {s : Tm Γ A} (x : S.Expansion s) where
    open Apply σ x public

    branch : ∀ η →
      let ρ = M.substitute (single s ∘ σ) η
          δ = M.substitute (split h) ρ
      in M.sound actual η F.≡
         F.subst (M.interpret C) (rebuilds h ρ) (M.sound (cast p b) δ)
    branch η = F.trans (F.cong (λ f → f η) sound) (at-environment (M.substitute (single s ∘ σ) η))
