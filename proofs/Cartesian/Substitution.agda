{-# OPTIONS --safe --without-K --two-level #-}

module Cartesian.Substitution where

open import Foundation
open import Cartesian.Faces
open import Cartesian.Extension
import Cartesian.Cover
open import PathRules using (Rules; module Derived)

private
  variable
    Δ I J K V W X Y Z L : Set
    i j : Level

-- Substitution under formal coordinates never captures an ambient
-- variable, including when the substitution identifies two variables.
embed-square : (τ : Y → Dim Z) (r : Dim Y) →
               act-dim (lift {I} τ) (embed r) ≡ embed (act-dim τ r)
embed-square τ (end b) = refl
embed-square τ (var x) = refl

lift-id : (x : I +ᵈ X) → lift var x ≡ var x
lift-id (bound i) = refl
lift-id (free x) = refl

lift-compose : (τ : Y → Dim Z) (σ : X → Dim Y) (x : I +ᵈ X) →
               (lift τ · lift σ) x ≡ lift (τ · σ) x
lift-compose τ σ (bound i) = refl
lift-compose τ σ (free x) = embed-square τ (σ x)

-- A face restriction can be interpreted either before or after the
-- assignment. This uses both directions, since checking an intersection
-- requires transporting its assumptions into the original diagram.
test-in : (r : Dim X) (b : Bool) (ρ : X → Dim V) →
          act-dim ρ r ≡ end b → Holds (test r b) ρ
test-in (end false) false ρ _ = tt
test-in (end true) true ρ _ = tt
test-in (var x) b ρ h = h

test-out : (r : Dim X) (b : Bool) (ρ : X → Dim V) →
           Holds (test r b) ρ → act-dim ρ r ≡ end b
test-out (end false) false ρ _ = refl
test-out (end true) true ρ _ = refl
test-out (var x) b ρ h = h

restrict-in : (φ : Face X) (σ : X → Dim Y) (ρ : Y → Dim V) →
              Holds φ (ρ · σ) → Holds (act σ φ) ρ
restrict-in (const true) σ ρ h = h
restrict-in (const false) σ ρ ()
restrict-in (at x b) σ ρ h = test-in (σ x) b ρ h
restrict-in (meet p q) σ ρ (a , b) = restrict-in p σ ρ a , restrict-in q σ ρ b
restrict-in (join p q) σ ρ (inl a) = inl (restrict-in p σ ρ a)
restrict-in (join p q) σ ρ (inr a) = inr (restrict-in q σ ρ a)

restrict-out : (φ : Face X) (σ : X → Dim Y) (ρ : Y → Dim V) →
               Holds (act σ φ) ρ → Holds φ (ρ · σ)
restrict-out (const true) σ ρ h = h
restrict-out (const false) σ ρ ()
restrict-out (at x b) σ ρ h = test-out (σ x) b ρ h
restrict-out (meet p q) σ ρ (a , b) = restrict-out p σ ρ a , restrict-out q σ ρ b
restrict-out (join p q) σ ρ (inl a) = inl (restrict-out p σ ρ a)
restrict-out (join p q) σ ρ (inr a) = inr (restrict-out q σ ρ a)

-- A family application pulls formal walls back along its actual arguments.
-- The predicate is on the complete fibre, including any further applications.
module Applied {I X : Set} (eq : (x y : X) → Dec (x ≡ y))
               (σ : I → Dim X) (wall : Face I) (ambient : Face X)
               (P : {V : Set} → (X → Dim V) → Set i)
               (stable : ∀ {V W} {ρ : X → Dim V} (τ : V → Dim W) → P ρ → P (τ · ρ))
               (rename : ∀ {V} {ρ τ : X → Dim V} → (∀ x → ρ x ≡ τ x) → P ρ → P τ) where
  module C = Cartesian.Cover X eq
  module Check = C.Intersections P stable rename ambient (act σ wall)

  Required = ∀ {V : Set} (ρ : X → Dim V) → Holds ambient ρ → Holds wall (ρ · σ) → P ρ

  sound : Check.Checked → Required
  sound ok ρ h p = Check.sound ok ρ h (restrict-in wall σ ρ p)

  complete : Required → Check.Checked
  complete all = Check.complete (λ ρ h p → all ρ h (restrict-out wall σ ρ p))

-- Pull back the formal diagram as well as its sides. The ambient
-- environment is unchanged. No new boundary is inferred from a value.
module Formal (σ : X → Dim Y) {A : Family Δ X V i} (w : Boundary L A) where
  family : Family Δ Y V i
  family ρ τ = A ρ (τ · σ)

  walls′ : Boundary L family
  walls′ = walls (λ l → act σ (face w l))
    (λ l ρ τ p → side w l ρ (τ · σ) (restrict-out (face w l) σ τ p))

  substitute : Ext w → Ext walls′
  substitute t = intro (λ ρ τ → apply t ρ (τ · σ))
    (λ l ρ τ p → boundary t l ρ (τ · σ) (restrict-out (face w l) σ τ p))

  coherent : Coherent w → Coherent walls′
  coherent h l k ρ τ p q = h l k ρ (τ · σ)
    (restrict-out (face w l) σ τ p) (restrict-out (face w k) σ τ q)

-- Two prefix groups are flattened by a renaming, not a diagonal rule.
flatten : I +ᵈ (J +ᵈ K) → Dim ((I +ᵈ J) +ᵈ K)
flatten (bound i) = var (bound (bound i))
flatten (free (bound j)) = var (bound (free j))
flatten (free (free k)) = var (free k)

project-twice : (φ : Face (I +ᵈ (J +ᵈ K))) →
                project (project φ) ≡ project (act flatten φ)
project-twice (const b) = refl
project-twice (at (bound i) b) = refl
project-twice (at (free (bound j)) b) = refl
project-twice (at (free (free k)) b) = refl
project-twice (meet p q) = cong₂ meet (project-twice p) (project-twice q)
project-twice (join p q) = cong₂ join (project-twice p) (project-twice q)

dependent-cong : {A : Set i} {B : A → Set j} (f : (a : A) → B a) →
                 {x y : A} (p : x ≡ y) → subst B p (f x) ≡ f y
dependent-cong f refl = refl

module Groups (R : Rules) (θ : I → Dim Δ) (η′ : J → Dim Δ)
              {A : Family Δ (I +ᵈ (J +ᵈ K)) V i} (w : Boundary L A) where
  open Derived R using (funext)
  module One = Prefix θ w
  module Two = Prefix η′ One.projected
  module Flat = Formal flatten w
  module Both = Prefix (merge θ η′) Flat.walls′

  shape : (l : L) → face Two.projected l ≡ face Both.projected l
  shape l = project-twice (face w l)

  args : (ρ : Δ → Dim V) (τ : K → Dim V) →
         merge (ρ · θ) (merge (ρ · η′) τ) ≡ (merge (ρ · merge θ η′) τ · flatten)
  args ρ τ = funext λ where
    (bound i) → refl
    (free (bound j)) → refl
    (free (free k)) → refl

  type : ∀ ρ τ → Two.residual ρ τ ≡ Both.residual ρ τ
  type ρ τ = cong (A ρ) (args ρ τ)

  -- The value agrees in the common fibre. The proof does not identify
  -- extensions carrying distinct boundary proofs or strengthen a type
  -- because the supplied θ happens to choose an endpoint.
  grouped : (t : Ext w) → ∀ ρ τ →
            subst (A ρ) (args ρ τ) (apply (Two.partial (One.partial t)) ρ τ)
            ≡ apply (Both.partial (Flat.substitute t)) ρ τ
  grouped t ρ τ = dependent-cong (apply t ρ) (args ρ τ)

  side-agrees : (t : Ext w) → ∀ l ρ τ p q →
    subst (A ρ) (args ρ τ) (side Two.projected l ρ τ p) ≡ side Both.projected l ρ τ q
  side-agrees t l ρ τ p q =
    trans (cong (subst (A ρ) (args ρ τ)) (sym (boundary (Two.partial (One.partial t)) l ρ τ p)))
      (trans (grouped t ρ τ) (boundary (Both.partial (Flat.substitute t)) l ρ τ q))

-- Weakening a partial application or first weakening its operands
-- gives the same result after the uniquely specified reassociation.
module Ambient (R : Rules) (θ : I → Dim Δ) (σ : Δ → Dim Y)
               {A : Family Δ (I +ᵈ X) V i} (w : Boundary L A) where
  open Derived R using (funext)
  module Before = Prefix θ w
  module After = Prefix (σ · θ) (pull σ w)

  coordinates : (ρ : Y → Dim V) (τ : X → Dim V) →
                merge ((ρ · σ) · θ) τ ≡ merge (ρ · (σ · θ)) τ
  coordinates ρ τ = funext λ where
    (bound x) → sym (act-assoc ρ σ (θ x))
    (free y) → refl

  type : ∀ ρ τ → reindex σ Before.residual ρ τ ≡ After.residual ρ τ
  type ρ τ = cong (A (ρ · σ)) (coordinates ρ τ)

  term : (t : Ext w) → ∀ ρ τ →
         subst (A (ρ · σ)) (coordinates ρ τ) (apply (weaken σ (Before.partial t)) ρ τ)
         ≡ apply (After.partial (weaken σ t)) ρ τ
  term t ρ τ = dependent-cong (apply t (ρ · σ)) (coordinates ρ τ)
