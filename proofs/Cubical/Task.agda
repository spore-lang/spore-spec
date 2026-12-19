{-# OPTIONS --safe --cubical=no-glue #-}

module Cubical.Task where

open import Cubical.Identity
open import Cubical.Kernel using (module Bridge)
open import Foundation using (ℕ; ⊥; ⊤; tt; List; _⊎_; sym; trans; ¬_)
open import Task.Tree using (Signature; Command; Protocol; Reply)
open import Task.Structured using
  (Cleanup; _thenᶜ_; Task; done; suspend; request-then; _>>=ᵗ_; map-task; with-resource; race-pair; all-list)
import Cubical.Kan as Kan
open import Agda.Builtin.Cubical.Sub using (Sub)
open import Agda.Primitive.Cubical using (itIsOne)

private variable
  i j k : Level
  X : Set i
  a b : X

-- Any uniform operation on a family commutes with `path-transport` up to
-- a concrete Path (no extra definitional reduction for transport is assumed).
natural : (A : X → Set j) (B : X → Set k) (f : (x : X) → A x → B x)
          (p : Path a b) (v : A a) →
          Path (path-transport B p (f a v)) (f b (path-transport A p v))
natural {a = a} A B f p v =
  path-induction (λ b r → Path (path-transport B r (f a v)) (f b (path-transport A r v)))
    (Bridge.id-to-path
      (trans (Bridge.path-to-id (path-transport-refl B (f a v)))
             (sym (Bridge.path-to-id (map (f a) (path-transport-refl A v)))))) p

-- The continuation can return a task at any result level. The request
-- family and its reply level are independent of that level.
module Suspension {i u v w} {X : Set i} (S : X → Protocol u v)
                  (A : X → Set w) (q : (x : X) → Command (S x)) where
  Next Result : X → Set (u ⊔ v ⊔ lsuc w)
  Next x = Reply (S x) (q x) → Task (S x) (A x)
  Result x = Task (S x) (A x)

  request-natural : {a b : X} (p : Path a b) (k : Next a) →
    Path (path-transport Result p (request-then (S a) (q a) k))
         (request-then (S b) (q b) (path-transport Next p k))
  request-natural = natural Next Result (λ x → request-then (S x) (q x))

-- Signatures and value types may depend on the path index. Because
-- `Cleanup` and `Task` are pure inductive data types, their combinators
-- transport naturally along any Path without handler or route obligations.
module Along {i} {X : Set i} (S : X → Signature) (A B : X → Set) where

  cleanup-then : (after : (x : X) → Cleanup (S x))
                 {a b : X} (p : Path a b) (c : Cleanup (S a)) →
                 Path (path-transport (λ x → Cleanup (S x)) p (c thenᶜ after a))
                      (path-transport (λ x → Cleanup (S x)) p c thenᶜ after b)
  cleanup-then after = natural (λ x → Cleanup (S x)) (λ x → Cleanup (S x))
                               (λ x c → c thenᶜ after x)

  task-bind : (f : (x : X) → A x → Task (S x) (B x))
              {a b : X} (p : Path a b) (t : Task (S a) (A a)) →
              Path (path-transport (λ x → Task (S x) (B x)) p (t >>=ᵗ f a))
                   (path-transport (λ x → Task (S x) (A x)) p t >>=ᵗ f b)
  task-bind f = natural (λ x → Task (S x) (A x)) (λ x → Task (S x) (B x))
                        (λ x t → t >>=ᵗ f x)

  task-map : (f : (x : X) → A x → B x)
             {a b : X} (p : Path a b) (t : Task (S a) (A a)) →
             Path (path-transport (λ x → Task (S x) (B x)) p (map-task (f a) t))
                  (map-task (f b) (path-transport (λ x → Task (S x) (A x)) p t))
  task-map f = natural (λ x → Task (S x) (A x)) (λ x → Task (S x) (B x))
                       (λ x t → map-task (f x) t)

  task-all : {a b : X} (p : Path a b) (xs : List (Task (S a) (A a))) →
             Path (path-transport (λ x → Task (S x) (List (A x))) p (all-list xs))
                  (all-list (path-transport (λ x → List (Task (S x) (A x))) p xs))
  task-all = natural (λ x → List (Task (S x) (A x)))
                     (λ x → Task (S x) (List (A x)))
                     (λ _ → all-list)

  task-race-left : (right : (x : X) → Task (S x) (A x))
                   {a b : X} (p : Path a b) (left : Task (S a) (A a)) →
                   Path (path-transport (λ x → Task (S x) (A x ⊎ A x)) p (race-pair left (right a)))
                        (race-pair (path-transport (λ x → Task (S x) (A x)) p left) (right b))
  task-race-left right =
    natural (λ x → Task (S x) (A x)) (λ x → Task (S x) (A x ⊎ A x))
            (λ x l → race-pair l (right x))

-- Pure task-constructing arrows `(a : A) -> Task S (B a)` live in the pure
-- cubical layer: filling a Kan box along an arrow observes the wall at every
-- argument without executing any host request.
module Function (A : Set) (B : A → Set) (S : Signature) where
  TaskArrow : Set₁
  TaskArrow = (a : A) → Task S (B a)

  on-wall : (wall : I → Partial i1 TaskArrow) (cap : Sub TaskArrow i1 (wall i0))
            (a : A) → Id (Kan.hcom i1 wall cap a) (wall i1 itIsOne a)
  on-wall wall cap a = refl

-- Distinct requests in `Task.suspend` remain distinct up to Path:
-- pure Task values never collapse observable requests.
module Distinct (S : Signature) where
  head-command : Command S → Task S ⊤ → Command S
  head-command _ (suspend q _) = q
  head-command fallback _ = fallback

  distinct-requests : (q₁ q₂ : Command S) →
                      ¬ Id q₁ q₂ →
                      ¬ Path (suspend {A = ⊤} q₁ (λ _ → done tt))
                             (suspend {A = ⊤} q₂ (λ _ → done tt))
  distinct-requests q₁ q₂ neq p =
    neq (Bridge.path-to-id (map (head-command q₁) p))
