{-# OPTIONS --safe --without-K #-}

-- Lift computations through matching objects. An upper computation
-- determines a lower family, but an arbitrary matching family of
-- lower computations need not share a clock or even its first request.
module Cartesian.MatchingArrow where

open import Foundation
open import Cartesian.Matching renaming (El to decode-type)
open import Cartesian.Faces using (Dim)
open import Cartesian.FamilySpace using (module Space)
open import Cartesian.Directed using (Chart; module Model; module Restrict)
open import Cartesian.Evaluation using (module Evaluate)
open import Cartesian.Uniform using (El; Kan)
open import Cartesian.Container using (IsSet)
open import Cartesian.Higher using (Iso; iso; encode; decode; back; forth)
open import Cartesian.Singular using (module Orders)
open import Cartesian.Traces using (module Trees)
open import PathRules using (Rules)
open import Task.Tree using (Signature; Command)

private
  variable
    i j k : Level

-- The graph of any map, displayed over its target, is equivalent
-- to its domain. No proof irrelevance for the comparison is used.
module Graph {i j} {X : Set i} {Y : Set j} (f : X → Y) where
  AtValue : Y → Set (i ⊔ j)
  AtValue y = Σ X λ x → f x ≡ y

  total : Iso (Σ Y AtValue) X
  encode total (_ , x , _) = x
  decode total x = f x , x , refl
  back total (_ , _ , refl) = refl
  forth total x = refl

module Universe (R : Rules) (C : Frame) {k} (I : Set k) (ends : Bool → I)
                (shrink : ∀ s → ends false ≡ s) (i : Level) =
  Model.Classify R I ends shrink (category C)
    (Obj C i) (AtSite C) (diagram C {Θ = ⊤} (λ _ → U C i))
    (classify C i) (decode-type C i)
    (λ A {p} {q} f → compatible C (U C i) p q f (decode (classifies C i) A))
    (decode-code C i)

module Programs (R : Rules) (S : Signature) (commands : IsSet (Command S)) where
  module T = Trees R S commands
  open T using (Program; map-compose; map-unit)

  -- The lower projection of a single program maps its return
  -- values to each site without executing any of its branches.
  protected : (C : Frame) (A : Obj C i) (j : Level) → Over C A j → Over C A j
  distribute : (C : Frame) (A : Obj C i) (j : Level) (D : Over C A j) (x : G C A) →
               Program (Fibre C A j D x) → Fibre C A j (protected C A j D) x

  protected empty _ _ _ = only
  protected (layer C J) (A , H) j (D , V) = protected C A j D ,
    λ u x a → Graph.AtValue (λ (z : Program (Σ (Fibre C A j D x) (V u x a))) →
      distribute C A j D x (T.Map.lift fst z))

  distribute empty _ _ _ _ _ = only
  distribute (layer C J) (A , H) j (D , V) (x , xs) z =
    distribute C A j D x (T.Map.lift fst z) , λ u →
    T.Map.lift (pick u) z , cong (distribute C A j D x) (map-compose (pick u) fst z)
    where
      pick : ∀ u → Fibre (layer C J) (A , H) j (D , V) (x , xs) →
                   Σ (Fibre C A j D x) (V u x (xs u))
      pick u (y , h) = y , h u

  -- Although the matching object may be large or disconnected,
  -- the type at *each site* is precisely the original trace type.
  local : (C : Frame) (A : Obj C i) (j : Level) (D : Over C A j)
          (p : Site C) (x : AtSite C A p) →
          Iso (Member C A j (protected C A j D) p x) (Program (Member C A j D p x))
  local empty _ _ _ ()
  local (layer C J) (A , H) j (D , V) (inl p) = local C A j D p
  local (layer C J) (A , H) j (D , V) (inr u) (x , a) =
    Graph.total (λ (z : Program (Σ (Fibre C A j D x) (V u x a))) →
      distribute C A j D x (T.Map.lift fst z))

  module Higher {i} (C : Frame) (A : Obj C i) (j : Level) (D : Over C A j)
                (p : Site C) (x : AtSite C A p) = Orders (local C A j D p x)

  -- Reading the distributed program commutes with actual observation
  -- at a vertex, even when the space of results has higher cells.
  reads : ∀ (C : Frame) (A : Obj C i) (j : Level) (D : Over C A j) (p : Site C) x z →
          encode (local C A j D p (read C A p x))
            (at-argument C A j (protected C A j D) p x (distribute C A j D x z)) ≡
          T.Map.lift (at-argument C A j D p x) z
  reads empty _ _ _ ()
  reads (layer C J) (A , H) j (D , V) (inl p) (x , xs) z =
    trans (reads C A j D p x (T.Map.lift fst z)) (map-compose fst (at-argument C A j D p x) z)
  reads (layer C J) (A , H) j (D , V) (inr u) x z = refl

  along-program : ∀ (C : Frame) (A : Obj C i) (j : Level) (D : Over C A j) (p q : Site C)
                  (f : Hom C p q) x z →
    encode (local C A j D q (project C A p q f x))
      (along C A j (protected C A j D) p q f x z) ≡
    T.Map.lift (along C A j D p q f x) (encode (local C A j D p x) z)
  along-program empty _ _ _ ()
  along-program (layer C J) (A , H) j (D , V) (inl p) (inl q) = along-program C A j D p q
  along-program (layer C J) _ _ _ (inl _) (inr _) ()
  along-program (layer C J) (A , H) j (D , V) (inr u) (inl q) _ (x , a) (_ , z , refl) =
    trans (reads C A j D q x (T.Map.lift fst z)) (map-compose fst (at-argument C A j D q x) z)
  along-program (layer C J) _ _ _ (inr _) (inr _) refl _ z = sym (map-unit (fst (snd z)))

  arrow : (C : Frame) (A : Obj C i) (j : Level) → Over C A j → Obj C (i ⊔ j)
  arrow C A j D = Pi C A j (protected C A j D)

  invoke : (C : Frame) (A : Obj C i) (j : Level) (D : Over C A j) (p : Site C) →
           AtSite C (arrow C A j D) p → (x : AtSite C A p) → Program (Member C A j D p x)
  invoke C A j D p g x = encode (local C A j D p x) (call C A j (protected C A j D) p g x)

  natural : ∀ (C : Frame) (A : Obj C i) (j : Level) (D : Over C A j)
            (p q : Site C) (f : Hom C p q) g x →
    invoke C A j D q (project C (arrow C A j D) p q f g) (project C A p q f x) ≡
    T.Map.lift (along C A j D p q f x) (invoke C A j D p g x)
  natural C A j D p q f g x =
    trans (cong (encode (local C A j D q (project C A p q f x)))
                (call-step C A j (protected C A j D) p q f g x))
          (along-program C A j D p q f x (call C A j (protected C A j D) p g x))

  -- Both directions and the paths witnessing their composites
  -- are available in an arbitrary diagram of extra variables.
  adjunction : ∀ (C : Frame) (Z : Obj C k) (A : Obj C i) (j : Level) (D : Over C A j) →
               Iso (Body C Z A j (protected C A j D)) (Map C Z (arrow C A j D))
  adjunction C Z A j D = abstracts C Z A j (protected C A j D)

  module Lines (C : Frame) {k} (I : Set k) (ends : Bool → I) (shrink : ∀ s → ends false ≡ s) where
    open Space R I ends shrink using (Context; change)
    open Model R I ends shrink (category C) using (module Again; module Realize)

    module For {X i} (J : Chart (category C) X) (A : Context X → Obj C i)
               (j : Level) (D : ∀ θ → Over C (A θ) j) where
      arrows : Context X → Obj C (i ⊔ j)
      arrows θ = arrow C (A θ) j (D θ)
      module Calls = Evaluate.Given R S commands (category C) I ends shrink J (diagram C A)
        (λ p θ → Member C (A θ) j (D θ) p)
        (λ {p} {q} f θ → along C (A θ) j (D θ) p q f)
        (diagram C arrows) (λ p θ → invoke C (A θ) j (D θ) p)
        (λ {p} {q} f θ → natural C (A θ) j (D θ) p q f)
      open Calls public using (module Domain; module Result; object; laws; whole; determined;
                               call; query; natural-call; apply-fill)

      module Type = Universe.Over R C I ends shrink (i ⊔ j) J
      code = Type.code arrows
      decodes : ∀ w t → Type.decode w t (code w t) ≡ El object w t
      decodes = Type.realizes arrows

      module Reindex {Y} (δ : X → Dim Y) where
        module Jδ = Restrict R J δ
        module Proof = Again J (diagram C arrows) δ
        open Proof public using (comparison; square; uniform; substitute; new-wall; module Tubes)

        fresh-arrows : Context Y → Obj C (i ⊔ j)
        fresh-arrows θ = arrow C (A (change δ θ)) j (D (change δ θ))

        recomputed : Kan (Realize.object Jδ.chart (diagram C fresh-arrows))
        recomputed = Proof.N.whole
        code-change = Universe.PullCode.stable R C I ends shrink (i ⊔ j) J δ arrows
