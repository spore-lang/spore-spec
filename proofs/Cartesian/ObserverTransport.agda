{-# OPTIONS --safe --without-K --two-level #-}

-- Relate syntactic transport through the universe to the actual
-- Cartesian coercion. No term denoting an equivalence or path
-- needs to be closed, or to act trivially on the shared type.
module Cartesian.ObserverTransport where

open import Foundation hiding (cast)
open import Purity.Lattice using (pure)
open import Cartesian.ObserverSyntax using (line; module Language)
open import Cartesian.Paired using (left; L; l)
open import Cartesian.OpenProducts using (evaluate)
open import Cartesian.Container using (IsSet)
open import Cartesian.Decision using (Decide)
open import Cartesian.Faces using (Dim)
open import Cartesian.PointedGlue using (Univalence)
open import Cartesian.PointedEquiv using (module Internal)
import Cartesian.Pointed as P
import Cartesian.PointedTransport as Transport
import Cartesian.GluePath as Glue
import Cartesian.ObserverModel as Sem
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules)

module For (M : Rules) (S : Signature) (s : IsSet (Command S))
    {X V : Set} (eq : Decide V) (u : ∀ {i} → Univalence i) where
  open Language S
  J = X → Dim V
  open Sem.For M S s J V u using (Env; ty; term)
  open Internal V using (module Types)

  private
    -- The open eliminator computes on the shared path by
    -- substitution and takes the target defaults on each row.
    reduce : ∀ {i} (A B : P.Type J i) (p : P.El (Types.P A B)) (a : P.El A) →
      (subst (λ Z → Z) (fst p) (fst a) ,
        (λ α → P.point B α (subst (λ Z → Z) (fst p) (fst a)))) ≡ Types.transport A B p a
    reduce (Z , H) (.Z , K) (refl , w) a = refl

  module AtEnv {g} {Γ : Ctx g} (γ : P.El (left (Env Γ))) where
    object : ∀ {i} → Ty Γ i → P.Type J i
    object A = P.specialize (left (Env Γ)) (L (ty A)) γ

    read : ∀ {i} {A : Ty Γ i} → Tm Γ pure A → P.El (object A)
    read {A = A} a = evaluate (left (Env Γ)) (L (ty A)) (l (term a)) γ

    module Along {i} (A B : Ty Γ i) where
      module T = Transport.Run M eq {X} {i} using (coe; agrees; module Along)
      module G = Glue.RunGlue M eq u (object A) (object B) using (run; reconstruct; module C)
      module C = Types.Given (object A) (object B) (u _ _) using (ua)

      Path = Eq line (code A) (code B)
      actual : ∀ (p : Tm Γ pure Path) a →
        read (coe p a) ≡ T.coe (object A) (object B) (read p) (read a)
      actual p a = trans (reduce (object A) (object B) (read p) (read a))
        (sym (T.agrees (object A) (object B) (read p) (read a)))

      id-route : ∀ (p : Tm Γ pure Path) a →
        read (coe p a) ≡ T.Along.via-id (object A) (object B) (read p) (read a)
      id-route p a = trans (reduce (object A) (object B) (read p) (read a))
        (sym (T.Along.bridge (object A) (object B) (read p) (read a)))

      -- Classification compares all interior readings and both
      -- endpoint equations, before reducing coercion.
      classifies : ∀ (e : Tm Γ pure (Equiv A B)) →
        read (to-path {A = A} {B = B} e) ≡ C.ua (read e)
      classifies e = refl

      via-glue : ∀ (e : Tm Γ pure (Equiv A B)) a →
        read (coe (to-path {A = A} {B = B} e) a) ≡ G.run (read e) (read a)
      via-glue e a = trans (actual (to-path {A = A} {B = B} e) a)
        (cong (λ t → G.C.through (object A) (object B) t (read a)) (G.reconstruct (read e)))
