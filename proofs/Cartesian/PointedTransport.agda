{-# OPTIONS --safe --without-K #-}

-- Run actual Cartesian coercion on the line decoded from a
-- universe path. Its two endpoint equations, including the
-- comparison of shared types, are part of the input.
module Cartesian.PointedTransport where

open import Foundation
open import Cartesian.Pointed
open import Cartesian.PointedEquality using (module Based; module Lines)
open import Cartesian.PointedEquiv using (module Internal; apply; path-to-equiv)
open import Cartesian.PointedKan using (module Cubes)
open import Cartesian.PointedEdges using (module Edges)
open import Cartesian.Faces using (Dim; var; end)
open import Cartesian.Context using (travel) renaming (point to input)
open import Cartesian.Uniform using (generic)
open import Cartesian.ProbeTypes using (module Model)
open import Cartesian.Axis using (module Display)
open import Cartesian.Higher using (encode; decode)
open import Cartesian.Decision using (Decide)
open import PathRules using (Rules)

module Run (R : Rules) {V} (eq : Decide V) {X i} where
  open Model R eq using (Env)
  open Display R eq using (Place)
  open Cubes R eq using (module For)
  open Internal V using (module Types; module Pair)
  open Lines V using (Path; witness)
  module Edge = Edges R V (U (Env X) i) using (Table; side; Boundary; classify)

  -- A table is the fresh-name data of the path. Normalize the
  -- two endpoints by equality elimination only with variable
  -- endpoints. No loop is identified with reflexivity.
  line : Edge.Table → Type (Place X) i
  line (Z , h) = Z , λ a → h (fst a) (snd a)

  across : ∀ t → El (Edge.side t false) → El (Edge.side t true)
  across t a = travel (For.coe (line t)) (input generic (end false) a) (end true)

  through : (A B : Type (Env X) i) → Σ Edge.Table (Edge.Boundary A B) → El A → El B
  through ._ ._ (t , refl , refl) a = across t a

  -- Use the inverse of the relative representation theorem.
  edge : (A B : Type (Env X) i) → El (Types.P A B) → Σ Edge.Table (Edge.Boundary A B)
  edge A B = decode (Edge.classify A B)

  classifies : ∀ A B p → encode (Edge.classify A B) (edge A B p) ≡ p
  classifies A B = Cartesian.Higher.forth (Edge.classify A B)

  coe : (A B : Type (Env X) i) → El (Types.P A B) → El A → El B
  coe A B p = through A B (edge A B p)

  agrees : ∀ A B p a → coe A B p a ≡ Types.transport A B p a
  agrees (Z , H) (.Z , K) (refl , h) a =
    For.cross (line (fst (edge (Z , H) (Z , K) (refl , h)))) generic a

  module Along (A B : Type (Env X) i) where
    open Types A B using (P)
    open Pair A B using (E; project)

    -- Check the bridge through the *different* Id eliminator.
    module Id = Based (U (Env X) i) A using (identity; Id; module Induction)
    module To = Based.Lines.Bridge (U (Env X) i) A V using (path-to-id)
    motive : Family (sum (U (Env X) i) Id.identity) i
    motive = fst , λ α z h → fst h

    via-id : El P → El A → El B
    via-id p a = Id.Induction.induct motive a B (To.path-to-id B p)

    bridge : ∀ p a → via-id p a ≡ Types.transport A B p a
    bridge p a = check B p a
      where
        check : ∀ C (q : El (Types.P A C)) x →
          Id.Induction.induct motive x C (To.path-to-id C q) ≡ Types.transport A C q x
        check (._ , _) (refl , _) x = refl

    module Given (u : Cartesian.PointedEquiv.IsEquiv (path-to-equiv {X = fst A} {fst B})) where
      open Types.Given A B u using (ua; compute)
      actual : ∀ e a → El (Path B (coe A B (ua e) a) (apply A B (project e) a))
      actual e a = subst (λ z → El (Path B z (apply A B (project e) a)))
        (sym (agrees A B (ua e) a)) (compute e a)

      converted : ∀ e a → El (Path B (via-id (ua e) a) (apply A B (project e) a))
      converted e a = subst (λ z → El (Path B z (apply A B (project e) a)))
        (sym (bridge (ua e) a)) (compute e a)
