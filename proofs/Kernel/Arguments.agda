{-# OPTIONS --safe --without-K --two-level #-}

-- A computed index fixes the type of the next parameter. Open the
-- remaining parameters as kernel variables or supply them as terms,
-- and compare both applications in their dependent result family.
module Kernel.Arguments where

import Syntax as K
open import Syntax hiding (fst; snd; refl)
open import Kernel.Pattern using (Fields; vacant; last; more; arrows; invoke; drop;
  Components; split; module Literal)
import Model as M
import Foundation as F
open F using (_≡_; refl; _,_; _×_; fst; snd)

-- Lift the ambient substitution past each variable. Both projections
-- come from the same field telescope, including empty telescopes.
context : ∀ {l} {Ω : Ctx l} {A : Ty Γ i} →
  Fields Γ A Δ → Sub Ω Γ → Ctx (l ⊔ i)
context {Ω = Ω} vacant σ = Ω
context {Ω = Ω} (last {A = A}) σ = Ω ▻ A [ σ ]
context (more h) σ = context h (lift σ)

ambient : (h : Fields Γ A Δ) (σ : Sub Θ Γ) → Sub (context h σ) Θ
ambient vacant σ = ident
ambient last σ = wk
ambient (more h) σ = wk ∘ ambient h (lift σ)

lift-fields : (h : Fields Γ A Δ) (σ : Sub Θ Γ) → Sub (context h σ) Δ
lift-fields vacant σ = σ
lift-fields last σ = lift σ
lift-fields (more h) σ = lift-fields h (lift σ)

bind : (h : Fields Γ A Δ) (σ : Sub Θ Γ) {D : Ty Δ k} →
  Tm Θ (arrows h D [ σ ]) → Tm (context h σ) (D [ lift-fields h σ ])
bind vacant σ u = u
bind last σ u = apply-top (cast (sub-Π σ) u)
bind (more h) σ {D} u = bind h (lift σ) {D} (apply-top (cast (sub-Π σ) u))

-- Feed each actual variable to the suspended callback. No closed
-- inhabitant or equality of sections is required.
apply : (h : Fields Γ A Δ) (σ : Sub Θ Γ) {D : Ty Δ k} (ρ : M.Env (context h σ)) →
  M.interpret (arrows h D) (M.substitute (σ ∘ ambient h σ) ρ) →
  M.interpret D (M.substitute (lift-fields h σ) ρ)
apply vacant σ ρ v = v
apply last σ ρ v = v (snd ρ)
apply (more h) σ {D} ρ v =
  apply h (lift σ) {D} ρ (v (snd (M.substitute (ambient h (lift σ)) ρ)))

private
  bound-at : (h : Fields Γ A Δ) (σ : Sub Θ Γ) {D : Ty Δ k}
    (u : Tm Θ (arrows h D [ σ ])) (ρ : M.Env (context h σ)) →
    M.sound (bind h σ {D} u) ρ ≡ apply h σ {D} ρ (M.sound u (M.substitute (ambient h σ) ρ))
  bound-at vacant σ u ρ = refl
  bound-at last σ u ρ = refl
  bound-at (more h) σ {D} u ρ = bound-at h (lift σ) {D} (apply-top (cast (sub-Π σ) u)) ρ

  invoked-at : (h : Fields Γ A Δ) (σ : Sub Θ Γ) {D : Ty Δ k}
    (f : Tm Γ (arrows h D)) (ρ : M.Env (context h σ)) →
    apply h σ {D} ρ (M.sound f (M.substitute (σ ∘ ambient h σ) ρ)) ≡
      M.sound (invoke h {D} f) (M.substitute (lift-fields h σ) ρ)
  invoked-at vacant σ f ρ = refl
  invoked-at last σ f ρ = refl
  invoked-at (more h) σ {D} f ρ = invoked-at h (lift σ) {D} (apply-top f) ρ

-- The two projections are compatible with the original argument.
commutes : (h : Fields Γ A Δ) (σ : Sub Θ Γ) (ρ : M.Env (context h σ)) →
  M.substitute (drop h ∘ lift-fields h σ) ρ ≡ M.substitute (σ ∘ ambient h σ) ρ
commutes vacant σ ρ = refl
commutes last σ ρ = refl
commutes (more h) σ ρ = F.cong fst (commutes h (lift σ) ρ)

-- Every compatible pair of assignments lifts, including those for
-- which the source language does not contain a closed literal.
private
  extend-one : ∀ {g e i} {Γ : Ctx g} {Θ : Ctx e} {A : Ty Γ i}
    (σ : Sub Θ Γ) (γ : M.Env Θ) (z : M.Env (Γ ▻ A)) →
    fst z ≡ M.substitute σ γ →
    F.Σ (M.Env (Θ ▻ A [ σ ])) λ ρ →
    (fst ρ ≡ γ) × (z ≡ M.substitute (lift {A = A} σ) ρ)
  extend-one σ γ (_ , a) refl = (γ , a) , refl , refl

joint : (h : Fields Γ A Δ) (σ : Sub Θ Γ) (γ : M.Env Θ) (δ : M.Env Δ) →
  M.substitute (drop h) δ ≡ M.substitute σ γ →
  F.Σ (M.Env (context h σ)) λ ρ →
  (M.substitute (ambient h σ) ρ ≡ γ) × (M.substitute (lift-fields h σ) ρ ≡ δ)
joint vacant σ γ δ eq = γ , refl , F.sym eq
joint (last {A = A}) σ γ δ eq =
  let ρ , p , q = extend-one {A = A} σ γ δ eq in ρ , p , F.sym q
joint (more {A = A} h) σ γ δ eq =
  let γ′ , p , q = extend-one {A = A} σ γ (M.substitute (drop h) δ) eq
      ρ , u , v = joint h (lift σ) γ′ δ q
  in ρ , F.trans (F.cong fst u) p , v

-- Work under both the ambient substitution and the prefix supplied
-- so far. The next argument is always read at its substituted type.
module Pair {u v w l m} {Ω : Ctx w} {Ξ : Ctx u} {Υ : Ctx v} {X : Ty Ξ l} {Y : Ty (Ξ ▻ X) m}
    (ρ : Sub Υ Ξ) (σ : Sub Ω Υ) (t : Tm Ω (K.Σ X Y [ ρ ] [ σ ])) where
  both = K.cast (K.chain (K.under (K.sub-Σ ρ) σ) (K.sub-Σ σ)) t
  head = K.fst both
  tail = K.cast (K.extend-at σ head) (K.snd both)

unpack : ∀ {l} {Ξ : Ctx l} (h : Fields Γ A Δ) (σ : Sub Θ Γ) (τ : Sub Ξ Θ) →
  Tm Ξ (A [ σ ] [ τ ]) → Sub Ξ (context h σ)
unpack vacant σ τ t = τ
unpack last σ τ t = extend τ t
unpack (more h) σ τ t =
  unpack h (lift σ) (extend τ (Pair.head σ τ t)) (Pair.tail σ τ t)

private
  unpacked : ∀ {l} {Ξ : Ctx l} (h : Fields Γ A Δ) (σ : Sub Θ Γ) (τ : Sub Ξ Θ)
    (t : Tm Ξ (A [ σ ] [ τ ])) (η : M.Env Ξ) →
    let ρ = M.substitute (unpack h σ τ t) η in
    (M.substitute (ambient h σ) ρ ≡ M.substitute τ η) ×
    (M.substitute (lift-fields h σ) ρ ≡
      M.substitute (split h) (M.substitute (σ ∘ τ) η , M.sound t η))
  unpacked vacant σ τ t η = refl , refl
  unpacked last σ τ t η = refl , refl
  unpacked (more h) σ τ t η =
    let p , q = unpacked h (lift σ) (extend τ (Pair.head σ τ t)) (Pair.tail σ τ t) η
    in F.cong fst p , q

-- Both ways of supplying the suffix use the very same call u, its
-- pointwise computation and the equation for the actual return site.
-- Keep a abstract here, so checking the application does not force
-- evaluation of the recursively computed index.
module Callback {e i j d k} {Ω : Ctx e} {A : Ty Ω i} (a : Tm Ω A)
    {B : Ty (Ω ▻ A) j} {Δ : Ctx d} (h : Fields (Ω ▻ A) B Δ) {D : Ty Δ k}
    (f : Tm Ω (Π A (arrows h D))) (u : Tm Ω (arrows h D [ single a ]))
    (pointwise : ∀ {l} {Ξ : Ctx l} (τ : Sub Ξ Ω) (η : M.Env Ξ) →
      M.sound (u ⟨ τ ⟩) η ≡ M.sound (f ⟨ τ ⟩) η (M.sound (a ⟨ τ ⟩) η))
    (at-site : ∀ {l} {Ξ : Ctx l} (τ : Sub Ξ Ω) (η : M.Env Ξ) →
      M.interpret (arrows h D) (M.substitute τ η , M.sound (a ⟨ τ ⟩) η))
    (from : ∀ {l} {Ξ : Ctx l} (τ : Sub Ξ Ω) (η : M.Env Ξ) →
      at-site τ η ≡ M.sound (u ⟨ τ ⟩) η) where
  private
    σ = single a
    written = apply-top f
  caller-context = context h σ
  body : Tm caller-context (D [ lift-fields h σ ])
  body = bind h σ {D} u

  private
    computed : (ρ : M.Env caller-context) →
      M.sound body ρ ≡ M.sound (invoke h {D} written) (M.substitute (lift-fields h σ) ρ)
    computed ρ = F.trans (bound-at h σ {D} u ρ)
      (F.trans (F.cong (apply h σ {D} ρ) (pointwise (ambient h σ) ρ))
        (invoked-at h σ {D} written ρ))

  module Open {l} {Ξ : Ctx l} (τ : Sub Ξ caller-context) (η : M.Env Ξ) where
    private
      ρ = M.substitute τ η
      prefix = ambient h σ ∘ τ
    computes = computed ρ

    from-site : apply h σ {D} ρ (at-site prefix η) ≡ M.sound (body ⟨ τ ⟩) η
    from-site = F.trans (F.cong (apply h σ {D} ρ) (from prefix η))
      (F.sym (bound-at h σ {D} u ρ))

  -- Equality of the field environments is enough, whether it comes
  -- from a syntactic substitution or from compatible semantic data.
  at-fields : (ρ : M.Env caller-context) (δ : M.Env Δ) →
    (p : M.substitute (lift-fields h σ) ρ ≡ δ) →
    F.subst (M.interpret D) p (M.sound body ρ) ≡ M.sound (invoke h {D} written) δ
  at-fields ρ _ refl = computed ρ

  module Compatible (γ : M.Env Ω) (δ : M.Env Δ)
      (agree : M.substitute (drop h) δ ≡ M.substitute σ γ) where
    private
      lifted = joint h σ γ δ agree
    assignment = fst lifted
    caller = fst (snd lifted)
    fields-agree = snd (snd lifted)
    computes = at-fields assignment δ fields-agree

  -- The explicit argument spine and the open expression have the
  -- same meaning. Transport the result along the equality of field
  -- assignments, without comparing functions by extensionality.
  module Supply {δ : Sub Ω Δ} (xs : Components h σ δ) where
    private module Given = Literal.Supplied {D = D} xs written u
    open Given public using (arguments; call)

    private
      tuple = cast (rev identity) (Literal.term xs)

    -- The assignments come from a single kernel substitution, which
    -- can itself be composed with any further substitution.
    substitution : Sub Ω caller-context
    substitution = unpack h σ ident tuple
    instantiated = body ⟨ substitution ⟩

    module After {l} {Ξ : Ctx l} (τ : Sub Ξ Ω) (η : M.Env Ξ) where
      private
        γ = M.substitute τ η
        projections = unpacked h σ ident tuple γ
      from-site = Given.After.resume τ η (from τ η)
      computes = Given.After.computes τ η (pointwise τ η)

      assignment = M.substitute (substitution ∘ τ) η
      caller = fst projections
      fields-agree = F.trans (snd projections) (Literal.opened xs γ)

      same-result : F.subst (M.interpret D) fields-agree (M.sound (instantiated ⟨ τ ⟩) η) ≡
        M.sound (call ⟨ τ ⟩) η
      same-result = F.trans (at-fields assignment (M.substitute δ γ) fields-agree) (F.sym computes)
