{-# OPTIONS --safe --without-K #-}

-- A dependent product can pass every raw test while one inhabited
-- fibre fails. At Bool a global function cannot select a Boolean
-- element equivariantly. The same obstruction applies at each leaf
-- of a general program, even with higher replies or divergence.
module Cartesian.Sections where

open import Foundation
open import Cartesian.Faces using (end)
open import Cartesian.Pointed
open import Cartesian.Bundle using (inject)
open import Cartesian.Container using (IsSet)
open import Cartesian.Monodromy using (Stationary; module For; module FiniteProbe)
open import Cartesian.Decision using (Decide; decided)
open import Cartesian.ProgramKan using (module Theorem)
open import Cartesian.Leaves using (module Control)
open import Cartesian.ProbeLines using (one; equal)
open import Cartesian.ProbeTypes using (module Model)
open import Cartesian.Slice using (Displayed; module Products)
open import PathRules using (Rules; module Derived)
open import Task.Tree using (Signature; Command)

high = lsuc lzero
Result : Set → Set₁
Result X = (⊤ ⊎ X) × Set
mark : (X : Set) → Result X → Pointed high
mark X (inl _ , _) = reset (Unit high) star
mark X (inr _ , Y) = reset ((X ≡ Bool) → Unit high ⊎ Y) (λ _ → inl star)

module Example (M : Rules) (twist : Bool ≡ Bool) (flips : cast twist true ≡ false) where
  open Derived M using (funext)
  open Model M (equal one) using (Env)
  open For M (equal one) using (module AtType)
  J = Env ⊥
  A : Type J high
  A = Set , λ _ _ → reset (Unit high) star
  D : Family A high
  D = Result , λ _ X _ → mark X

  -- The family is inhabited everywhere and actually has a
  -- uniform pure section. No empty-domain vacuity is involved.
  constant : El (product A D)
  constant = (λ _ → inl tt , Bool) , λ _ _ _ → star
  private
    distinct : ¬ (true ≡ false)
    distinct ()
    action : (b : Bool) → ¬ (cast twist b ≡ b)
    action true fix = distinct (trans (sym fix) flips)
    action false fix = distinct (cancel twist (trans flips (sym fix)))
      where
        cancel : ∀ {Y : Set} (p : Bool ≡ Y) → cast p true ≡ cast p false → true ≡ false
        cancel refl e = e

    tag : Set → Result Bool
    tag Y = inr true , Y
    active = fst ∘ mark Bool
    change : ∀ {X Y : Set} (p : X ≡ Y) (x : X) →
      subst active (cong tag p) (λ _ → inr x) ≡ (λ _ → inr (cast p x))
    change refl x = refl

  higher : ¬ IsSet (fst A)
  higher set = action true (cong (λ p → cast p true) (set twist refl))
  undecidable : ¬ Decide (fst A)
  undecidable d = higher (decided d)

  domain : AtType.All A
  domain = AtType.from-loops A λ _ _ _ _ → unit _ _
    where
      unit : ∀ (u v : Unit high) → u ≡ v
      unit star star = refl

  point-at-bool : El A
  point-at-bool = Bool , λ _ → star
  Y = specialize A D point-at-bool
  turns : ¬ Stationary Y
  turns d = distinct (trans (sym e) flips)
    where
      read : Unit high ⊎ Bool → Bool
      read (inl _) = false
      read (inr b) = b
      e : cast twist true ≡ true
      e = cong (λ f → read (f refl)) (trans (sym (change twist true))
        (d (λ ()) (tag Bool) (cong tag twist) (λ _ → inr true)))

  bad : ¬ Displayed A D
  bad d = turns (λ α → d α Bool star)
  no-fibre : ¬ AtType.All Y
  no-fibre K = turns (FiniteProbe.to-loops M one Y K)

  module With (S : Signature) (s : IsSet (Command S)) where
    open Control M S s using (Tree; Leaf; TreeOf; discrete-tree)
    open Runtime M S s using (arrow)
    open Theorem M S s using (returned; leaf)

    module Here = Products.Constant M S s Y using (F; G; pure; protected)
    at-bool-pure : ¬ AtType.All Here.F
    at-bool-pure K = turns (Here.pure (FiniteProbe.to-loops M one Here.F K))
    at-bool-protected : ¬ AtType.All Here.G
    at-bool-protected K = turns (Here.protected (FiniteProbe.to-loops M one Here.G K))

    -- Restriction to an actual constant argument can expose the
    -- otherwise unreachable, bad return.
    module Check = Products.Test M S s one A D using (TestResult; Pure; Protected;
      from-result; from-pure; from-protected)
    not-displayed : ¬ Check.TestResult
    not-displayed = bad ∘ Check.from-result
    not-uniform-pure : ¬ Check.Pure
    not-uniform-pure = bad ∘ Check.from-pure
    not-uniform-protected : ¬ Check.Protected
    not-uniform-protected = bad ∘ Check.from-protected

    private
      Sections = (X : Set) → TreeOf (Result X)
      move : ∀ {X Y : Set} → X ≡ Y → Result X → Result Y
      move p (inl t , Z) = inl t , Z
      move p (inr x , Z) = inr (cast p x) , Z
      step : ∀ {X Y} (p : X ≡ Y) (a : Result X) → move p a ≡ subst Result p a
      step refl (inl _ , _) = refl
      step refl (inr _ , _) = refl

      stable : (f : Sections) {X Y : Set} (p : X ≡ Y) →
        (fst (f X) , (move p ∘ snd (f X))) ≡ f Y
      stable f {X} refl = cong (fst (f X) ,_) (funext λ l → step refl (snd (f X) l))

      fixed : ∀ (f : Sections) l → move twist (snd (f Bool) l) ≡ snd (f Bool) l
      fixed f l = cong (λ g → g l)
        (inject {A = λ t → Leaf t → Result Bool} discrete-tree (stable f twist))

      absent : (b : Result Bool) → move twist b ≡ b → ∀ x → ¬ (fst b ≡ inr x)
      absent (inl _ , _) _ x ()
      absent (inr b , _) e _ _ = action b (cong (get ∘ fst) e)
        where
          get : ⊤ ⊎ Bool → Bool
          get (inl _) = false
          get (inr v) = v

      none : (f : Sections) (X : Set) (l : Leaf (fst (f X))) → X ≡ Bool →
             ∀ x → ¬ (fst (snd (f X) l) ≡ inr x)
      none f .Bool l refl = absent _ (fixed f l)

      unique : ∀ X (v : Result X) → (X ≡ Bool → ∀ x → ¬ (fst v ≡ inr x)) →
        ∀ (a b : fst (mark X v)) → a ≡ b
      unique X (inl _ , _) _ star star = refl
      unique X (inr x , _) h a b = funext λ p → abort (h p x refl)

      at-leaf : ∀ (f : Sections) X l (a b : fst (mark X (snd (f X) l))) → a ≡ b
      at-leaf f X l = unique X (snd (f X) l) (none f X l)

    protected : AtType.All (arrow A D)
    protected = AtType.from-loops (arrow A D) λ α f p h →
      funext λ X → funext λ u → funext λ l → at-leaf f X l _ _

    pure : AtType.All (product A D)
    pure = AtType.from-loops (product A D) λ α f p h →
      funext λ X → funext λ u → at-leaf (λ T → returned , λ _ → f T) X leaf _ _
