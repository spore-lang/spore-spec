{-# OPTIONS --safe --without-K #-}

-- A raw square in exactly the universe and the protected arrow
-- used in the positive result. Local equality at each comparison
-- does not supply the missing equalities BETWEEN comparisons.
module Cartesian.RawBoundary where

open import Foundation
open import Cartesian.Uniform
open import Cartesian.Faces using (Dim; end; _·_)
open import Cartesian.FourEdges using (module Probe)
open import Cartesian.Pointed using (Type; Pointed; reset; forget; U; module Runtime)
open import Cartesian.PointedKan using (module Cubes)
open import Cartesian.PointedEquiv using (constant)
open import Cartesian.Axis using (module Display)
open import Cartesian.ProgramKan using (module Theorem)
open import Cartesian.Anchored using (Joint)
open import Cartesian.Presentation using (Map; at; carries; tube; module Retract)
open import Cartesian.Container using (IsSet)
open import Cartesian.Decision using (Decide)
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules; module Derived)

module For (R : Rules) {V} (eq : Decide V)
           (twist : Bool ≡ Bool) (flips : cast twist true ≡ false) where
  open Derived R using (funext)
  open Probe V using (tables; module Pattern; module Read; choose; boundary)
  open Display R eq using (Place; follow)
  J = Place Bool
  module Check {i} {Z : Set i} (H : Z → Pointed i) where
    A : Type J i
    A = Z , λ _ → H
    module K = Cubes.For R eq A using (line; module Fill)
    P : Z → Set i
    P z = fst (H z)

    private
      stays : ∀ {a b : Place Bool} (p : a ≡ b) z x → subst (λ _ → P z) p x ≡ x
      stays refl z x = refl
      put : Map (tables P) K.line
      at put w t = id
      carries put f {t} e (z , a) = cong (z ,_) (funext λ ρ →
        stays (follow f {t} e ρ) z (a (ρ · ren f)))
      get : Map K.line (tables P)
      at get w t = id
      carries get f {t} e x = sym (carries put f {t} e x)
      module Transfer = Retract put get (λ _ _ _ → refl)

    module Given (z : Z) (u x y : P z)
        (change : _≡_ {A = Joint P P} (z , u , x) (z , u , y)) (distinct : ¬ (x ≡ y)) where
      private
        b = Pattern.input R P z (choose u x y) (sym change)
      problem : Tube K.line (end false) boundary
      problem = tube put b
      impossible : ¬ Filler problem
      impossible d = distinct (Read.force R P b (Transfer.lower b d) z x y refl refl refl refl)
      no-kan : ¬ Kan K.line
      no-kan k = impossible (k problem)
      incoherent : ¬ K.Fill.Coherent problem
      incoherent c = impossible (K.Fill.from-paths problem c)
      no-common : ¬ K.Fill.Common problem
      no-common c = impossible (K.Fill.solve problem c)

  -- Mark one element of a small type. The cap marks none.
  private
    P : Set → Set₁
    P Z = Z → Pointed lzero
    blank : ∀ Z → P Z
    blank _ _ = reset ⊤ tt
    mark : ∀ Z → Z → P Z
    mark _ x y = reset (⊤ ⊎ (x ≡ y)) (inl tt)
    turn : ∀ {X Y} (p : X ≡ Y) x → _≡_ {A = Joint P P}
      (X , blank X , mark X x) (Y , blank Y , mark Y (cast p x))
    turn refl x = refl
    change : _≡_ {A = Joint P P} (Bool , blank Bool , mark Bool true) (Bool , blank Bool , mark Bool false)
    change = trans (turn twist true) (cong (λ y → Bool , blank Bool , mark Bool y) flips)
    distinct : ¬ (mark Bool true ≡ mark Bool false)
    distinct p = split (subst (λ X → ∀ x y → _≡_ {A = X} x y)
      (cong (λ h → fst (h false)) p) only (inl tt) (inr refl))
      where
        only : ∀ (x y : ⊤ ⊎ (true ≡ false)) → x ≡ y
        only (inl _) (inl _) = refl
        only (inr ()) _
        only (inl _) (inr ())
        split : ¬ (_≡_ {A = ⊤ ⊎ (false ≡ false)} (inl tt) (inr refl))
        split ()

  module Universe = Check.Given (snd (U J lzero) ((λ _ → end false) , end false))
    Bool (blank Bool) (mark Bool true) (mark Bool false) change distinct

  module Arrow (S : Signature) (s : IsSet (Command S)) where
    open Theorem R S s using (returned; leaf)
    A : Type J lzero
    A = ⊤ , λ _ _ → reset ⊤ tt
    D = constant A (U J lzero)
    F = Runtime.arrow R S s A D
    module K = Cubes.Program R eq A D S s using (line)

    private
      H = snd F ((λ _ → end false) , end false)
      M = λ z → fst (H z)
      now : Set → fst F
      now Z x = returned , λ _ → Z
      copy : ∀ Z → P Z → M (now Z)
      copy Z m _ _ _ = m
      pack : Joint P P → Joint M M
      pack (Z , a , b) = now Z , copy Z a , copy Z b
      -- A position in this ONE fixed tree, not a general extractor.
      separates : ¬ (copy Bool (mark Bool true) ≡ copy Bool (mark Bool false))
      separates p = distinct (cong (λ k → k tt tt leaf) p)

    module Counter = Check.Given H (now Bool) (copy Bool (blank Bool))
      (copy Bool (mark Bool true)) (copy Bool (mark Bool false)) (cong pack change) separates
    open Counter public using (problem; impossible; incoherent; no-common)
    no-kan : ¬ Kan K.line
    no-kan = Counter.no-kan
