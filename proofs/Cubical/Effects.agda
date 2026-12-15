{-# OPTIONS --safe --cubical=no-glue #-}

module Cubical.Effects where

open import Cubical.Identity
open import Cubical.Kernel using (module Bridge)
open import Foundation using (ℕ; ⊥; ⊤; tt; _,_; fst; sym; trans; ¬_)
open import Effects.Tree using (Signature; Tree; _⊕_; Arrow; ask; done; Command)
import Effects.Rows as Rows
import Effects.Handler as Handler
import Effects.Activation as Activation
import Effects.Scoped as Scoped
import Cubical.Kan as Kan
open import Agda.Builtin.Cubical.Sub using (Sub)
open import Agda.Primitive.Cubical using (itIsOne)

private variable
  i j k : Level
  X : Set i
  a b : X

-- For an operation provided uniformly on the whole family, transporting
-- the result agrees by a path with applying it to the transported input.
-- This is deliberately not a new definitional reduction for transport.
natural : (A : X → Set j) (B : X → Set k) (f : (x : X) → A x → B x)
          (p : Path a b) (v : A a) →
          Path (path-transport B p (f a v)) (f b (path-transport A p v))
natural {a = a} A B f p v =
  path-induction (λ b r → Path (path-transport B r (f a v)) (f b (path-transport A r v)))
    (Bridge.id-to-path
      (trans (Bridge.path-to-id (path-transport-refl B (f a v)))
             (sym (Bridge.path-to-id (map (f a) (path-transport-refl A v)))))) p

-- Signatures may themselves depend on the path index. The assumptions
-- explicitly ask for coherent families of routes, arms and responders.
-- Merely agreeing at one runtime label supplies none of these families.
module Along {i j k} {X : Set i} (S T : X → Signature)
             (A : X → Set j) (B : X → Set k) where
  route : (routes : (x : X) → Rows.Route (S x) (T x))
          {a b : X} (p : Path a b) (v : Tree (S a) (A a)) →
          Path (path-transport (λ x → Tree (T x) (A x)) p (Rows.widen (routes a) v))
               (Rows.widen (routes b) (path-transport (λ x → Tree (S x) (A x)) p v))
  route routes = natural (λ x → Tree (S x) (A x)) (λ x → Tree (T x) (A x))
                         (λ x → Rows.widen (routes x))

  handle : (ret : (x : X) → A x → Tree (T x) (B x))
           (arms : (x : X) → Handler.Arms (S x) (T x) (B x))
           {a b : X} (p : Path a b) (v : Tree (S a ⊕ T a) (A a)) →
           Path (path-transport (λ x → Tree (T x) (B x)) p (Handler.handle (ret a) (arms a) v))
                (Handler.handle (ret b) (arms b)
                  (path-transport (λ x → Tree (S x ⊕ T x) (A x)) p v))
  handle ret arms = natural (λ x → Tree (S x ⊕ T x) (A x)) (λ x → Tree (T x) (B x))
                            (λ x → Handler.handle (ret x) (arms x))

  module Cleanup (M N : X → Signature) where
    open Scoped using (Block)

    Input : X → Set j
    Input x = Block (S x ⊕ T x) (M x ⊕ N x) (A x)

    Output : X → Set k
    Output x = Block (T x) (N x) (B x)

    close : (ret : (x : X) → A x → Output x)
            (arms : (x : X) → Scoped.Arms (S x) (T x) (N x) (B x))
            (serve : (x : X) → Scoped.Service (M x) (N x))
            {a b : X} (p : Path a b) (v : Input a) →
            Path (path-transport Output p (Scoped.handle (ret a) (arms a) (serve a) v))
                 (Scoped.handle (ret b) (arms b) (serve b) (path-transport Input p v))
    close ret arms serve =
      natural Input Output (λ x → Scoped.handle (ret x) (arms x) (serve x))

    defer : (job : (x : X) → Tree (M x ⊕ N x) ⊤)
            {a b : X} (p : Path a b) (v : Input a) →
            Path (path-transport Input p (Scoped.defer (job a) v))
                 (Scoped.defer (job b) (path-transport Input p v))
    defer job = natural Input Input (λ x → Scoped.defer (job x))

module Function {i j} (A : Set i) (B : A → Set j) (S : Signature) where
  -- Fill the entire dependent effectful arrow and then observe a call.
  -- No command is executed when constructing the function.
  on-wall : (wall : I → Partial i1 (Arrow S A B)) (cap : Sub (Arrow S A B) i1 (wall i0))
            (a : A) → Id (Kan.hcom i1 wall cap a) (wall i1 itIsOne a)
  on-wall wall cap a = refl

module Distinct (S : Signature) (Slot : Set) where
  open Activation.Activate S Slot

  destination : Tree (mark ℕ) ⊤ → ℕ
  destination (done _) = 0
  destination (ask q k) = fst q

  no-collapse : (ρ : Env) (s : Slot) (q : Command S) →
                ¬ (Id (Env.local ρ q) (Env.caller ρ s q)) →
                ¬ Path (invoke ρ (ask (direct , q) (λ _ → done tt)))
                       (invoke ρ (ask (parameter s , q) (λ _ → done tt)))
  no-collapse ρ s q neq p = neq (Bridge.path-to-id (map destination p))
