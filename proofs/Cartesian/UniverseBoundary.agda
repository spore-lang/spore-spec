{-# OPTIONS --safe --without-K #-}

-- A dependent sum and a classifier all of whose decoded types
-- pass the tests. Neither total space admits unrestricted filling
-- of raw boxes, even though both have transport in every name.
module Cartesian.UniverseBoundary where

open import Foundation
open import Cartesian.Faces using (Dim; end; _·_)
open import Cartesian.Uniform using (Kan)
open import Cartesian.Bits using (bits-set)
open import Cartesian.Container using (module SetRules)
open import Cartesian.Anchored using (Joint; Separates)
open import Cartesian.ProbeTypes using (Code; family; from-set; module Model)
open import Cartesian.ProbeLines using (one; module Probe)
open import Cartesian.ProbeTest using (module Test)
open import Cartesian.ProbeContext using (extend)
open import Cartesian.FibrantProbe using (module Theory)
open import PathRules using (Rules; module Derived)

Arity = ⊥ → Dim ⊤

module Example (R : Rules) (twist : Bool ≡ Bool) (flips : cast twist true ≡ false) where
  open Derived R using (funext)
  open Theory R one using (eq; Admits; fixed; travel; module Over)
  open Probe R eq using (Travel; plug)
  open Test R eq using (module Criterion; module Extend)
  open Model R eq using (pointwise)
  open SetRules R using (prop)

  module Check {i} {Z : Set i} (P : Z → Set i) where
    C : Code Arity i
    C = Z , λ _ → P
    module Square = Extend C using (L; separates)
    necessary : Kan Square.L → Separates P P
    necessary K z u x y e = cong (λ f → f (λ ()))
      (Square.separates K z (λ _ → u) (λ _ → x) (λ _ → y)
        (cong (λ p → fst p , (λ _ → fst (snd p)) , (λ _ → snd (snd p))) e))

  module Sum where
    base : Code Arity (lsuc lzero)
    base = Set , λ _ _ → Set
    fibre : family base lzero
    fibre = (λ _ → ⊤) , λ _ Y _ _ → ⊤ ⊎ Y

    argument : Admits base
    fixed argument = Criterion.Build.all base (pointwise base (λ _ _ _ _ _ e → cong (λ p → snd (snd p)) e))
    travel argument _ _ _ _ = id

    results : Over.Displayed base fibre
    fixed (results δ Y g) =
      let C = Over.result base fibre (λ ρ → ρ · δ) Y g
      in Criterion.Build.all C (pointwise C (from-set C (prop (λ _ _ → refl))))
    travel (results δ Y g) _ _ _ _ = id

    total = extend base fibre
    movement : Travel total
    movement _ _ _ _ = id
    module Try = Check (snd total (λ ())) using (necessary; module Square)
    private
      P = snd total (λ ())
      blank : ∀ Y → P (Y , tt)
      blank Y = ⊤ , inl tt
      mark : ∀ Y → Y → P (Y , tt)
      mark Y y = ⊤ , inr y
      turn : ∀ {X Y : Set} (p : X ≡ Y) x → _≡_ {A = Joint P P}
        ((X , tt) , blank X , mark X x) ((Y , tt) , blank Y , mark Y (cast p x))
      turn refl x = refl
      bit : ⊤ ⊎ Bool → Bool
      bit (inl _) = false
      bit (inr x) = x
      different : ¬ (true ≡ false)
      different ()

    impossible : ¬ Kan Try.Square.L
    impossible K = different (cong (λ q → bit (snd q))
      (Try.necessary K (Bool , tt) (blank Bool) (mark Bool true) (mark Bool false)
        (trans (turn twist true) (cong (λ y → (Bool , tt) , blank Bool , mark Bool y) flips))))

  module Classifier where
    -- A code gives a set for the shared part and a pointed small
    -- type at each reading. Every mark can be completed using the
    -- chosen points. No set condition is imposed on those types.
    Discrete : Set → Set
    Discrete Y = ∀ x y → (p q : _≡_ {A = Y} x y) → p ≡ q
    Tag = Σ Set Discrete
    Pointed = Σ Set id
    P : Tag → Set₁
    P z = fst z → Pointed
    module Try = Check P using (C; necessary; module Square)
    codes = Try.C
    decode : family codes lzero
    decode = fst , λ α z f x → fst (f x)
    movement : Travel codes
    movement _ _ _ _ = id

    valid : Over.Displayed codes decode
    fixed (valid δ z g) =
      let C = Over.result codes decode (λ ρ → ρ · δ) z g
      in Criterion.Build.all C (pointwise C (from-set C (snd z _ _)))
    travel (valid δ z g) l s t x _ = snd (g (plug t · l) x)

    private
      unique : ∀ {Y} (s t : Discrete Y) → s ≡ t
      unique s t = funext λ x → funext λ y → funext λ p → funext λ q →
        prop (s x y) (s x y p q) (t x y p q)
      bits : Discrete Bool
      bits _ _ = bits-set
      blank : ∀ z → P z
      blank z _ = ⊤ , tt
      mark : ∀ z → fst z → P z
      mark z x y = (⊤ ⊎ (x ≡ y)) , inl tt
      turn : ∀ {X Y : Set} (p : X ≡ Y) (s : Discrete X) (t : Discrete Y) x →
        _≡_ {A = Joint P P}
          ((X , s) , blank (X , s) , mark (X , s) x)
          ((Y , t) , blank (Y , t) , mark (Y , t) (cast p x))
      turn {X} refl s t x = cong (λ u → (X , u) , blank (X , u) , mark (X , u) x) (unique s t)
      z : Tag
      z = Bool , bits
      only : ∀ (a b : ⊤ ⊎ (true ≡ false)) → a ≡ b
      only (inl _) (inl _) = refl
      only (inr ()) _
      only _ (inr ())
      absent : ¬ (mark z true ≡ mark z false)
      absent e = split (subst (λ T → ∀ x y → _≡_ {A = T} x y)
        (cong (λ m → fst (m false)) e) only (inl tt) (inr refl))
        where
          split : ¬ (_≡_ {A = ⊤ ⊎ (false ≡ false)} (inl tt) (inr refl))
          split ()

    impossible : ¬ Kan Try.Square.L
    impossible K = absent (Try.necessary K z (blank z) (mark z true) (mark z false)
      (trans (turn twist bits bits true) (cong (λ y → z , blank z , mark z y) flips)))
