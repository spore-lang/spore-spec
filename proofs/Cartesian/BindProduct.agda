{-# OPTIONS --safe --without-K #-}

-- Full Cartesian filling along ANY substitution of one name
-- block into the parameters and a distinguished filling name.
-- The hypotheses concern pure data before forming the product.
module Cartesian.BindProduct where

open import Foundation
open import Cartesian.Uniform
open import Cartesian.Faces using (Dim; _+ᵈ_)
open import Cartesian.Context using (Transport)
open import Cartesian.Decision using (Decide)
open import Cartesian.Container using (IsSet)
open import Cartesian.ProbeTypes using (Code; family; pi; module Model)
open import Cartesian.ProbeFamily using (at-code; at-family)
open import Cartesian.ProbeArrow using (module Interpretation)
open import Cartesian.Observed using (module AtProbe)
open import Cartesian.ProbeTest using (module Test)
open import Cartesian.Axis using (module Display)
open import Cartesian.AxisProduct using (module Products)
open import Cartesian.BindAxis using (module Bind)
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules)

module Along (R : Rules) {U} (eq : Decide U) {X Y i j} (δ : X → Dim (⊤ +ᵈ Y))
             (A : Code (Model.Env R eq X) i) (D : family A j) where
  open Model R eq using (Env)
  open Bind R eq using (eval)
  open Display R eq using (object)
  module Old = AtProbe R eq A using (Covered; Table)
  module OldReturn = AtProbe.Returns R eq A D using (ReturnKan; module Given)
  A′ = at-code (eval δ) A
  D′ = at-family (eval δ) A D
  module New = Products.Domain R eq A′ using (Covered)
  module Return = Products.Domain.Over R eq A′ D′ using (ResultCoe; family-at; module Given; module Application)

  open Bind.Along R eq δ A using (collect; reads)

  covered : Old.Covered → New.Covered
  covered cover α t x y =
    let a = α , t
        (g , p) = cover (eval δ a) x y
    in collect a x g , trans (reads a x g) p

  module Given (cover : Old.Covered) (returns : OldReturn.ReturnKan)
               (argument : Transport (object A′)) (codomain : Return.ResultCoe) where
    private
      module Fixed = OldReturn.Given cover returns using (module Pure; module Protected)
      module Variable = Return.Given (covered cover) argument codomain using (pure; module Runtime)

    module Build {k} (F : Code (Env X) k) = Bind.Along.Build R eq δ F

    module Pure = Build (pi A D) Fixed.Pure.all Variable.pure

    module Runtime (S : Signature) (s : IsSet (Command S)) where
      open Interpretation R S s using (arrow)
      open Build (arrow A D) (Fixed.Protected.all S s) (Variable.Runtime.protected S s)
        public using (L; whole; coe; module Reindex)
      open Return.Application S s public using (call; natural-call; apply-fill; functions)
      computes : object L ≡ functions
      computes = refl
