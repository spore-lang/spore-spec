{-# OPTIONS --safe --cubical #-}

-- One space-valued model with both directed changes of context
-- and the Cartesian coordinate along which the types themselves vary.
module Cubical.DirectedArrow where

open import Foundation
open import Cartesian.Descent using (Graph)
open import Cartesian.Free using (module Paths)
open import Cartesian.Directed using (Chart; module Model; module Restrict)
open import Cartesian.Faces using (Dim)
open import Cartesian.Evaluation using (module Evaluate)
open import Cartesian.Uniform hiding (move)
open import Cartesian.FamilySpace using (module Space)
open import Cartesian.Singular using (module Orders)
open import Cartesian.Higher using (Iso; iso)
open import Cartesian.Traces using (module Trees)
open import Cartesian.Container using (IsSet)
open import Task.Tree using (Signature; Command)
open import Cubical.FreeProduct using (module Product)
open import Cubical.FreeUniverse using (module Classify)
open import Cubical.Kernel using (model; module Bridge)

module Interpretation {a} (G : Graph a) {k} (I : Set k) (ends : Bool → I)
                      (shrink : ∀ s → ends false ≡ s) where
  open Paths G
  open Product G using (module Pi; terminal)
  open Classify G using (module Universe)
  open Space model I ends shrink using (Context; change)
  open Model model I ends shrink category using (module Realize; module Again)
  open Bridge using (path-to-id; funext)
  private
    variable
      i j : Level
      c d : Vertex

  -- Displayed families varying along the filling coordinate, classified
  -- as whole diagrams, not merely as unrelated types at each vertex.
  module Classifier (i : Level) where
    open Universe i renaming (El to fibre)

    module InContext {X l} (Z : Context X → Action l) where
      module M θ = Codes.Context (Z θ)
      Families = ∀ θ → Over (Z θ) i
      Maps = ∀ θ → M.Mapping θ

      classification : Iso Families Maps
      classification = iso (λ D θ → In.classify (Z θ) (D θ))
                           (λ h θ → In.realize (Z θ) (h θ))
                           (λ D → funext λ θ → Iso.back (In.round (Z θ)) (D θ))
                           (λ h → funext λ θ → Iso.forth (In.round (Z θ)) (h θ))

      module Higher = Orders classification

    closed : Action i → Over terminal i
    B (closed A) c _ = F A c
    push (closed A) f _ = move A f

    write : Action i → ∀ c → F U c
    write A c = Codes.Context.local (In.classify terminal (closed A)) c tt

    restrict-code : (A : Action i) {c d : Vertex} (p : Walk c d) → run U p (write A c) ≡ write A d
    restrict-code A stop = refl
    restrict-code A (f ▹ p) = restrict-code A p

    module LineCodes = Model.Classify model I ends shrink category (Action i) F
      (diagram {Θ = ⊤} (λ _ → U)) write (B fibre) restrict-code (λ _ _ → refl)

    module Univalent = LineCodes.Univalence
      (λ c X Y → PathsFrom.Equivalent X Y)
      (λ c X Y → PathsFrom.univalence X Y)
      (λ c X Y e → fst (PathsFrom.point e stop))
      (λ c X Y e x → PathsFrom.compute X e stop x)

  module Runtime (S : Signature) (commands : IsSet (Command S)) where
    open Trees model S commands using (Program; module Map; map-unit; map-compose; module Silent; silent-map)

    protected : ∀ {A : Action i} → Over A j → Over A j
    B (protected D) c x = Program (B D c x)
    push (protected D) f x = Map.lift (push D f x)

    -- The single lift on a composite agrees with the generated
    -- transition at every depth, including silent and request nodes.
    carried : ∀ {A : Action i} (D : Over A j) (p : Walk c d) x z →
              convey (protected D) p x z ≡ Map.lift (convey D p x) z
    carried D stop x z = sym (map-unit z)
    carried {A = A} D (f ▹ p) x z =
      trans (carried D p (move A f x) (Map.lift (push D f x) z))
            (map-compose (push D f x) (convey D p (move A f x)) z)

    arrow : ∀ {A : Action i} → Over A j → Action (a ⊔ i ⊔ j)
    arrow D = Pi.functions (protected D)

    module For {X i j} (J : Chart category X)
               (A : Context X → Action i) (D : ∀ θ → Over (A θ) j) where
      arrows : Context X → Action (a ⊔ i ⊔ j)
      arrows θ = arrow (D θ)

      module P θ = Pi (protected (D θ))
      module Calls = Evaluate.Given model S commands category I ends shrink J (diagram A)
        (λ c θ → B (D θ) c) (λ u θ → convey (D θ) u) (diagram arrows) (λ _ θ → P.call θ)
        (λ u θ g x → trans (sym (path-to-id (P.application θ u g x)))
                           (carried (D θ) u x (P.call θ g x)))
      open Calls public using (module Domain; module Result; object; laws; whole; determined;
                               call; query; natural-call; apply-fill)

      -- A real tube of infinite silent programs, including its
      -- agreement on every edge and at every later argument.
      module Delay where
        module Body θ = P.Context θ terminal
        body : ∀ θ → Body.Body θ
        Body.value (body θ) c _ x = Silent.z _
        Body.edge (body θ) f _ x = Bridge.id-to-path (silent-map (push (D θ) f x))

        section : ∀ c θ → F (arrows θ) c
        section c θ = Body.local (Body.curry θ (body θ)) c tt

        acts : ∀ {c d} (p : Walk c d) θ → run (arrows θ) p (section c θ) ≡ section d θ
        acts stop θ = refl
        acts (f ▹ p) θ = acts p θ

        module Run = Result.Global section acts
        remains : ∀ r φ w t (x : El Domain.object w t) ρ →
                  call w t (fill (whole (Run.input r φ)) w t) x ρ ≡ Silent.z _
        remains r φ w t x ρ = cong (λ g → call w t g x ρ) (Run.retained r φ w t)

      module Type = Classifier.LineCodes.Over (a ⊔ i ⊔ j) J
      code = Type.code arrows
      decode-code : ∀ w t → Type.decode w t (code w t) ≡ El object w t
      decode-code = Type.realizes arrows

      module Reindex {Y} (δ : X → Dim Y) where
        module Proof = Again J (diagram arrows) δ
        open Proof public using (comparison; square; uniform; substitute; new-wall; module Tubes)
        module Jδ = Restrict model J δ

        -- Rebuild from the two substituted inputs, with no transport
        -- of a pre-existing function space or of its filling operation.
        fresh-arrows : Context Y → Action (a ⊔ i ⊔ j)
        fresh-arrows θ = arrow {A = A (change δ θ)} (D (change δ θ))
        recomputed : Kan (Realize.object Jδ.chart (diagram fresh-arrows))
        recomputed = Proof.N.whole
        code-change = Classifier.LineCodes.PullCode.stable (a ⊔ i ⊔ j) J δ arrows
