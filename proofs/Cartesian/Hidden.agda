{-# OPTIONS --safe --without-K #-}

-- Why representability matters. The second bit is offered to an
-- open probe but can never occur in a table: the very same cube
-- can also be probed at an endpoint. Every ACTUAL argument and
-- result has all the operations used by BindProduct.
module Cartesian.Hidden where

open import Foundation
open import Cartesian.Faces using (Dim; end; var; act-dim; _·_; _+ᵈ_)
open import Cartesian.Uniform
open import Cartesian.Decision using (Decide)
open import Cartesian.Container using (IsSet)
open import Cartesian.Context using (Transport)
open import Cartesian.Anchored using (Joint)
open import Cartesian.ProbeTypes using (Code; Based; family; pi; from-set; module Model)
open import Cartesian.ProbeTest using (module Test)
open import Cartesian.ProbeArrow using (module Interpretation)
open import Cartesian.Observed using (module AtProbe)
open import Cartesian.Axis using (module Display)
open import Cartesian.BindProduct using (module Along)
open import Cartesian.BindAxis using (module Bind)
open import Cartesian.FrozenProbe using (module Represent)
open import Cartesian.ProgramKan using (module Theorem)
open import Cartesian.Corners using (Token; eq)
open import Cartesian.Palette using (module Example)
open import Cartesian.Bits using (bits-set)
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules; module Derived)

OnlyOpen : Dim ⊤ → Set
OnlyOpen (end _) = ⊥
OnlyOpen (var _) = ⊤

access : (⊤ → Dim ⊤) → Bool → Set
access _ false = ⊤
access α true = OnlyOpen (α tt)

A : Code (⊤ → Dim ⊤) lzero
A = Bool , access
D : family A (lsuc lzero)
D = (λ _ → Set) , λ α x y Y → Token x → Y → Set

module Given (R : Rules) where
  open Derived R using (funext)
  open Model R eq using (Env; Rows; AnchoredAt; pointwise; module Realize)
  open Display R eq using (Move; object; all-times; module With)
  open AtProbe R eq A using (Table; Covered; module Returns)
  open Test R eq using (module Criterion; module Extend)

  private
    zeroes : Env ⊤
    zeroes _ = end false

    closed : ∀ d → ¬ OnlyOpen (act-dim zeroes d)
    closed (end _) ()
    closed (var _) ()

    hidden : ∀ α → ¬ Table α true
    hidden α h = closed (α tt) (h zeroes)

  never : ∀ w t (a : El (Realize.object A) w t) → fst a ≡ false
  never w t (false , _) = refl
  never w t (true , h) = abort (at-end (env w tt) (h (λ _ → end false)))
    where
      at-end : ∀ d → ¬ OnlyOpen (act-dim (λ (_ : Names w) → end false) d)
      at-end (var _) ()
      at-end (end _) ()

  no-cover : ¬ Covered
  no-cover c = hidden var (fst (c var true tt))

  module Domain = Criterion.Build A (pointwise A (from-set A bits-set)) using (whole; all; stable)

  returns : Returns.ReturnKan D
  returns α true h = abort (hidden α h)
  returns α false h = Criterion.Build.all (Returns.along D α false h)
    (pointwise (Returns.along D α false h) (λ β Y u x y e → funext λ ()))

  module AllNames {Y} (δ : ⊤ → Dim (⊤ +ᵈ Y)) where
    open Along R eq δ A D using (A′; module Return)

    private
      hidden-at : ∀ α t → ¬ Display.Entry R eq A′ true (α , t)
      hidden-at α t h = impossible (δ tt) (h zeroes)
        where
          query = Cartesian.Faces.merge (λ (_ : ⊤) → act-dim zeroes t) (zeroes · α)
          impossible : ∀ d → ¬ OnlyOpen (act-dim query d)
          impossible (end _) ()
          impossible (var (Cartesian.Faces.bound _)) = closed t
          impossible (var (Cartesian.Faces.free x)) = closed (α x)

      movement : Move A′
      movement α s t n false g = tt
      movement α s t n true g = abort (hidden-at α s g)

    argument : Transport (object A′)
    argument = Represent.Steps.transport R eq A′ movement
    fills : Kan (object A′)
    fills = Bind.Along.Build.whole R eq δ A Domain.all movement

    result : Return.ResultCoe
    result α false g = Represent.Steps.transport R eq (Return.family-at α false g)
      (λ β s t n Y h → λ ())
    result α true g = abort (hidden-at α (end false) (λ β → g β (end false)))

  module Counter (loop : Bool ≡ Bool) (flips : cast loop true ≡ false) where
    open Example R loop flips using (turn; predicate; disjoint)

    -- Use the square test after just weakening the one old name.
    module Detect (C : Code (Env ⊤) (lsuc lzero))
      (write : Set → fst C) (mark : ∀ Y → ⊤ ⊎ Y → Extend.V C (write Y))
      (sees : ¬ (mark Bool (inr false) ≡ mark Bool (inr true))) where

      impossible : ¬ Kan (Extend.L C)
      impossible K = sees (sym (Extend.separates C K (write Bool) (mark Bool (inl tt))
        (mark Bool (inr true)) (mark Bool (inr false))
        (cong (λ d → write (fst d) , mark (fst d) (fst (snd d)) , mark (fst d) (snd (snd d))) turn)))

    module Pure = Detect (pi A D) (λ Y _ → Y) (λ Y m α x y t → predicate Y m)
      (λ p → disjoint (cong (λ k → k var true tt tt) p))

    module Protected (S : Signature) (s : IsSet (Command S)) where
      open Theorem R S s using (returned; leaf)
      open Interpretation R S s using (arrow)
      open Detect (arrow A D) (λ Y _ → returned , λ _ → Y)
        (λ Y m α x y l t → predicate Y m)
        (λ p → disjoint (cong (λ k → k var true tt leaf tt) p)) public using (impossible)
