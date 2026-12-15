{-# OPTIONS --safe --cubical=no-glue --two-level #-}

module Cubical.Applications where

open import Cubical.Kernel using (model)
open import Syntax
open import Model using (Env; interpret; ⊥; sound; substitute)
import Consistency
import Paths
import Foundation as Base
import Effects.Language as Scoped
open import Effects.Tree using (∅)
open import Cubical.Identity using (I; i0; i1; Partial)
open import Agda.Builtin.Cubical.Sub renaming (Sub to Cap)
import Cubical.Kan as K
import Cubical.Kernel as C
import Views.Families as F
import Views.Endomorphisms as E
import Arithmetic.Integer as Int
open import Agda.Builtin.Equality using (_≡_) renaming (refl to rfl)

-- Instantiate the same intrinsic rules whose interpretation is checked
-- in Paths and Model, including an open dependent function space.
pointwise : {f g : Tm Γ (Π A B)} →
  Tm (Γ ▻ A) (Id (apply-top f) (apply-top g)) → Tm Γ (Id f g)
pointwise = funext model

round-trip : (x : Tm Γ A) →
  Tm Γ (Path model (path-to-id (id-to-path {R = model} (refl x))) (refl x))
round-trip x = id-round (refl x)

-- The laws of this instance use the concrete no-glue derivation of
-- function extensionality. Mapping cannot manufacture a missing value.
module Option = F.Named model
module Mapped = E.Lifted model

present : E.program Option.option-functor (F.some (Int.pos 20)) ≡ F.some (Int.pos 41)
present = Mapped.success

absent : E.program Option.option-functor F.none ≡ F.none
absent = Mapped.failure

right-unit : ∀ {X} (x : F.Option X) →
  F.Monad.bind Option.option-monad x (F.Monad.pure Option.option-monad) ≡ x
right-unit = F.Monad.return-right Option.option-monad

-- The interpreted term is an actual line, in every environment. The
-- equations reduce even after substitution into an arbitrary endpoint.
start : {x y : Tm Γ A} (p : Tm Γ (Path model x y)) (σ : Sub Δ Γ) (ρ : Env Δ) →
        sound (p ⟨ σ ⟩) ρ i0 ≡ sound x (substitute σ ρ)
start p σ ρ = rfl

end : {x y : Tm Γ A} (p : Tm Γ (Path model x y)) (σ : Sub Δ Γ) (ρ : Env Δ) →
      sound (p ⟨ σ ⟩) ρ i1 ≡ sound y (substitute σ ρ)
end p σ ρ = rfl

id-β : {x : Tm Γ A} (D : Ty (Γ ▻ A ▻ witness x) j) (d : Tm Γ (D [ at-id (refl x) ]))
       (ρ : I → Env Γ) (σ : I → I) (r : I) →
       sound (id-induction D d (refl x)) (ρ (σ r)) ≡ sound d (ρ (σ r))
id-β D d ρ σ r = rfl

composition : {x y : Tm Γ A} (ρ : I → Env Γ) (φ : I)
              (wall : (r : I) → Partial φ (interpret (Id x y) (ρ r))) →
              Cap (interpret (Id x y) (ρ i0)) φ (wall i0) →
              interpret (Id x y) (ρ i1)
composition {A = A} {x} {y} ρ =
  K.compose-id (λ r → interpret A (ρ r)) (λ r → sound x (ρ r)) (λ r → sound y (ρ r))

computes : {f g : Tm Γ (Π A B)}
           (h : Tm (Γ ▻ A) (Id (apply-top f) (apply-top g))) (ρ : Env Γ) →
           sound (pointwise h) ρ ≡
           C.Bridge.path-to-id {a = sound f ρ} {b = sound g ρ}
             (λ r a → C.Bridge.id-to-path (sound h (ρ Base., a)) r)
computes h ρ = Paths.unfolds model h ρ

-- These statements quantify over all checked derivations, including
-- those containing concrete paths and discharged handlers.
no-false-path : Tm ε (Path model zero (suc zero)) → ⊥
no-false-path = Paths.distinct

no-false-program : Program ε ∅ (Path model zero (suc zero)) → ⊥
no-false-program p = no-false-path (discharge p)

no-type-collapse : Program ε ∅ (Id (code Empty) (code Unit)) → ⊥
no-type-collapse p = Consistency.distinct-types (discharge p)

no-false-scoped : Scoped.Scoped ε ∅ ∅ (Path model zero (suc zero)) → ⊥
no-false-scoped p with C.Bridge.path-to-id (Scoped.closed p)
... | ()

no-scoped-collapse : Scoped.Scoped ε ∅ ∅ (Id (code Empty) (code Unit)) → ⊥
no-scoped-collapse p = Model.transport (Model.inverse (Scoped.closed p)) Base.tt
