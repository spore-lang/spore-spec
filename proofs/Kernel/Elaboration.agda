{-# OPTIONS --safe --without-K --two-level #-}

-- The interface between the first-order checker and the open core.
-- A declaration supplies the interpretation of each of its binders
-- once, before the caller, implicit arguments or expected type are known.
open import Foundation
open import Cartesian.Decision using (Decide)

module Kernel.Elaboration {Name : Set} (names : Decide Name) where

open import Inference.Telescope names
open import Agda.Primitive using (SSetω)
import Syntax as K
import Model as M
import Kernel.Spine as S

private
  variable
    d g i j k : Level
    Γ : K.Ctx g
    Θ : K.Ctx k

-- The very same body index is used by source readback and by the open
-- kernel. A projection is a lookup in the simultaneous substitution.
-- The constructors contain no reduction or semantic equality premise.
module Return {d j} {Δ : K.Ctx d} where
  open K using (Ty; Tm; Sub; _≈_; _≃_; _[_]; _⟨_⟩; extend; top; wk; rev; chain; extend-wk)

  data Select : ∀ {g} {Γ : K.Ctx g} {A : Ty Γ j} →
      Body → Sub Δ Γ → Tm Γ A → {T : Ty Δ j} → Tm Δ T → SSetω where
    nil : ∀ {A : Ty Γ j} {T : Ty Δ j} {σ : Sub Δ Γ} →
      A [ σ ] ≈ T → Select empty σ (K.nil {A = A}) (K.nil {A = T})
    here : ∀ {A : Ty Γ j} {T : Ty Δ j} {σ : Sub Δ Γ}
      (p : A [ σ ] ≈ T) (x : Tm Δ T) →
      Select (use 0) (extend σ (K.cast (rev p) x)) top x
    there : ∀ {A : Ty Γ i} {B : Ty Γ j} {T : Ty Δ j} {σ : Sub Δ Γ}
      {n} {t : Tm Γ B} {x : Tm Δ T} (y : Tm Δ (A [ σ ])) →
      Select (use n) σ t x → Select (use (suc n)) (extend σ y) (t ⟨ wk ⟩) x

  convert : ∀ {A : Ty Γ j} {T : Ty Δ j} {σ : Sub Δ Γ} {b} {t : Tm Γ A} {x : Tm Δ T} →
    Select b σ t x → A [ σ ] ≈ T
  convert (nil {σ = σ} p) = chain (K.sub-List σ) (K.List-cong p)
  convert (here {σ = σ} p x) = chain (extend-wk σ (K.cast (rev p) x) _) p
  convert (there {σ = σ} y s) = chain (extend-wk σ y _) (convert s)

  reduces : ∀ {A : Ty Γ j} {T : Ty Δ j} {σ : Sub Δ Γ} {b} {t : Tm Γ A} {x : Tm Δ T}
    (s : Select b σ t x) → K.cast (convert s) (t ⟨ σ ⟩) ≃ x
  reduces (nil {σ = σ} p) = K.then-eq (K.cast-chain (K.sub-List σ) (K.List-cong p) _)
    (K.then-eq (K.cast-cong (K.List-cong p) (K.sub-nil σ)) (K.cast-nil p))
  reduces (here {σ = σ} p x) =
    let y = K.cast (rev p) x in
    K.then-eq (K.cast-chain (extend-wk σ y _) p _)
      (K.then-eq (K.cast-cong p (K.sub-top σ y)) (K.cast-back p x))
  reduces (there {σ = σ} {t = t} y s) =
    K.then-eq (K.cast-chain (extend-wk σ y _) (convert s) _)
      (K.then-eq (K.cast-cong (convert s) (K.sub-wk σ y t)) (reduces s))

module InContext {d j} {Δ : K.Ctx d} (infer : Code → Choice Code)
    (decode : Code → M.Env Δ → Set j) where
  open Over infer

  -- 'bind' interprets one well-classified variable or constant in
  -- the current domain. The continuation can use the actual term.
  -- 'end' identifies the actual return syntax and its type code.
  -- Select determines both the conversion and the canonical term.
  data Schema (p : Pattern) (body : Body) : ∀ {g i} {Γ : K.Ctx g} {A : K.Ty Γ i} →
      Prefix → List Binder → K.Sub Δ Γ → K.Tm Γ A → SSetω where
    end : ∀ {A : K.Ty Γ j} {b : K.Tm Γ A} {σ : K.Sub Δ Γ} {ρ}
      {T : K.Ty Δ j} {x : K.Tm Δ T} → Return.Select body σ b x →
      (∀ t → inst (static ρ) (values ρ) p ≡ hit t → M.interpret T ≡ decode t) →
      Schema p body ρ [] σ b
    bind : ∀ {A : K.Ty Γ i} {B : K.Ty (K._▻_ Γ A) k} {b : K.Tm (K._▻_ Γ A) B}
      {σ : K.Sub Δ Γ} {ρ l ls} (read : ∀ v → Has ρ l v → K.Tm Δ (K._[_] A σ)) →
      (∀ v h → Schema p body (snoc ρ l v) ls (K.extend σ (read v h)) b) →
      Schema p body ρ (l ∷ ls) σ (K.lam b)

  record Compiled {g i} {Γ : K.Ctx g} {A : K.Ty Γ i} (σ : K.Sub Δ Γ)
      (f : K.Tm Γ A) (t : Code) : SSetω where
    constructor compiled
    field
      raw target : K.Ty Δ j
      substituted : K.Tm Δ raw
      spine : S.Spine σ f substituted
      convert : K._≈_ raw target
      reduced : K.Tm Δ target
      lookup-step : K._≃_ (K.cast convert substituted) reduced
      represents : M.interpret target ≡ decode t

    term = K.cast convert (S.call spine)
    reduces : K._≃_ term reduced
    reduces = K.then-eq (K.cast-cong convert (S.beta spine)) lookup-step

    -- The restricted source proof is refl of the returned variable.
    reflexivity : K.Tm Δ (K.Id term reduced)
    reflexivity = K.cast (K.Id-cong (K.reverse reduces) K.equal) (K.refl reduced)

    preserves : (τ : K.Sub Θ Δ) (γ : M.Env Θ) →
      M.sound (K._⟨_⟩ term τ) γ ≡ M.sound (K._⟨_⟩ reduced τ) γ
    preserves τ γ = cong (λ v → v γ) (M.computation (K.reindex reduces τ))

  apply-feed : ∀ {A : K.Ty Γ i} {b : K.Tm Γ A} {σ : K.Sub Δ Γ} {p body ρ ls τ t} →
    Schema p body ρ ls σ b → Feed ρ ls τ →
    inst (static τ) (values τ) p ≡ hit t → Compiled σ b t
  apply-feed {b = b} {σ} {p} {τ = τ} {t} (end {T = T} {x = x} s eq) h r =
    compiled _ T (K._⟨_⟩ b σ) S.done (Return.convert s) x (Return.reduces s) (eq t
      (trans (cong (λ γ → inst (static γ) (values γ) p) h) r))
  apply-feed (bind read next) (v , h , rest) r =
    let open Compiled (apply-feed (next v h) rest r)
    in compiled raw target substituted (S.more (read v h) spine) convert reduced lookup-step represents

  Implements : ∀ {A : K.Ty Γ i} → Program → K.Sub Δ Γ → K.Tm Γ A → SSetω
  Implements src = Schema (result (signature src)) (returns src) (prefix [] []) (telescope (signature src))

  module Given {A : K.Ty Γ i} {b : K.Tm Γ A} {σ : K.Sub Δ Γ} (src : Program)
      (schema : Implements src σ b) where
    private f = signature src
    open In infer
    synth : ∀ a want (d : Apply.Derivation f a want) → Compiled σ b (Apply.output f a want d)
    synth a want d = apply-feed schema (assemble f a want d) (output-type f a want d)

    check : ∀ a t → Apply.Derivation f a (hit t) → Compiled σ b t
    check a t d = apply-feed schema (assemble f a (hit t) d) (checked-result f a t (snd d))

    -- Interpret the checked call at its *declared* result code. Compare
    -- two independent solutions along the supplied index path. Equality
    -- of pairs, or proof irrelevance of interpreted elements, would not
    -- suffice here.
    meaning : ∀ a t → Apply.Derivation f a (hit t) → (γ : M.Env Δ) → decode t γ
    meaning a t d γ =
      let open Compiled (check a t d) in
      cast (cong (λ F → F γ) represents) (M.sound term γ)

    agrees : ∀ a {t u} (e : t ≡ u) (d : Apply.Derivation f a (hit t))
      (d′ : Apply.Derivation f a (hit u)) (γ : M.Env Δ) →
      subst (λ v → decode v γ) e (meaning a t d γ) ≡ meaning a u d′ γ
    agrees a {t} refl d d′ γ =
      cong (λ h → meaning a t h γ) (Apply.coherent f a (hit t) d d′)
