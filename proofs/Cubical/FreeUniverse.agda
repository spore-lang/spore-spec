{-# OPTIONS --safe --cubical #-}

module Cubical.FreeUniverse where

open import Foundation
open import Cartesian.Descent using (Graph)
open import Cartesian.Free using (module Paths)
open import Cartesian.Higher using (Iso; iso; encode; decode; forth; module Identity)
open import Cartesian.Singular using (module Orders)
open import Cubical.FreeProduct using (module Product)
open import Cubical.Identity using (Path; constant; _∧_)
open import Cubical.Kernel using (module Bridge)
open import Agda.Builtin.Cubical.Glue using (_≃_)
open import Cubical.Glue using (identity; Target; single)
open Bridge using (path-to-id; id-to-path)

module Classify {a} (G : Graph a) where
  open Paths G
  open Product G

  -- One universe per size. A code knows the types at all future
  -- walks, and an actual function between them for each transition.
  module Universe (j : Level) where
    types : Relations terminal (lsuc j) j
    Y types _ _ = Set j
    R types _ _ U V = U → V

    module Codes = Sections types
    U : Action (a ⊔ lsuc j)
    U = Codes.functions

    El : Over U j
    B El c T = Codes.call T tt
    push El f T = Codes.along T stop f tt

    module In {i} (Z : Action i) where
      open Codes.Context Z hiding (module Higher)

      private
        pack : Over Z j → Body
        value (pack D) c z _ = B D c z
        edge (pack D) f z _ = push D f z

        unpack : Body → Over Z j
        B (unpack b) c z = value b c z tt
        push (unpack b) f z = edge b f z tt

      classify : Over Z j → Mapping
      classify D = curry (pack D)

      -- Decoding a non-strict map also uses the path between
      -- the restricted code and the code at the restricted value.
      realize : Mapping → Over Z j
      realize m = unpack (uncurry m)

      round : Iso (Over Z j) Mapping
      round = iso classify realize (λ D → cong unpack (beta (pack D))) eta

      module Higher = Orders round

      fibre : ∀ D c z → B El c (local (classify D) c z) ≡ B D c z
      fibre D c z = refl

      transition : ∀ D {c d} (f : Edge c d) z →
                   push El f (local (classify D) c z) ≡ push D f z
      transition D f z = refl

    -- Equivalences include a square on each generating edge.
    -- In particular the equivalences at distinct walks cannot be
    -- chosen independently of the transition maps.
    module PathsFrom {c} (X : F U c) where
      private
        at : F U c → ∀ {d} → Walk c d → Set j
        at T p = Codes.answer T p tt

        act : ∀ T {d e} (p : Walk c d) (f : Edge d e) → at T p → at T (p ∙ f ▹ stop)
        act T p f = Codes.along T p f tt

      record Equivalent (Y : F U c) : Set (a ⊔ j) where
        field
          point : ∀ {d} (p : Walk c d) → at X p ≃ at Y p
          natural : ∀ {d e} (p : Walk c d) (f : Edge d e) x →
                    Path (fst (point (p ∙ f ▹ stop)) (act X p f x))
                         (act Y p f (fst (point p) x))
      open Equivalent public

      unit : Equivalent X
      point unit p = identity _
      natural unit p f x = constant _

      private
        Nodes = ∀ {d} (p : Walk c d) → Target (at X p)
        original : Nodes
        original p = at X p , identity _

        Links : Nodes → Set (a ⊔ j)
        Links n = ∀ {d e} (p : Walk c d) (f : Edge d e) →
          Σ (fst (n p) → fst (n (p ∙ f ▹ stop))) λ g →
            ∀ x → Path (fst (snd (n (p ∙ f ▹ stop))) (act X p f x)) (g (fst (snd (n p)) x))

        Total = Σ (F U c) Equivalent

        assemble : (n : Nodes) → Links n → Total
        Codes.answer (fst (assemble n l)) p _ = fst (n p)
        Codes.along (fst (assemble n l)) p f _ = fst (l p f)
        point (snd (assemble n l)) p = snd (n p)
        natural (snd (assemble n l)) p f = snd (l p f)

        -- Contract the types with their equivalences first. Over
        -- identities there is just a map together with a path to it.
        join : (n : Nodes) → _≡_ {A = Nodes} original n → (l : Links n) → (X , unit) ≡ assemble n l
        join .original refl l = path-to-id (λ r → assemble original
          (λ p f → (λ x → snd (l p f) x r) , λ x s → snd (l p f) x (r ∧ s)))

        opaque
          shrink : (z : Total) → (X , unit) ≡ z
          shrink (Y , e) = join (λ p → at Y p , point e p)
            (path-to-id (λ r {d} p → id-to-path (single (at X p) (at Y p , point e p)) r))
            (λ p f → act Y p f , natural e p f)

      univalence : ∀ Y → Iso (X ≡ Y) (Equivalent Y)
      univalence = Identity.code X Equivalent unit shrink

      ua : ∀ {Y} → Equivalent Y → X ≡ Y
      ua {Y} = decode (univalence Y)

      private
        transport-to : ∀ {Y} (w : X ≡ Y) {d} (p : Walk c d) x →
                       subst (λ T → at T p) w x ≡ fst (point (encode (univalence Y) w) p) x
        transport-to refl p x = refl

      compute : ∀ {Y} (e : Equivalent Y) {d} (p : Walk c d) x →
                subst (λ T → at T p) (ua {Y} e) x ≡ fst (point e p) x
      compute {Y} e {d} p x = trans (transport-to {Y} (ua {Y} e) {d} p x)
        (cong (λ (h : Equivalent Y) → fst (point h p) x) (forth (univalence Y) e))
