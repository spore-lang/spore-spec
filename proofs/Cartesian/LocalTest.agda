{-# OPTIONS --safe --without-K #-}

-- Detect a bad local reading without enumerating the probe.
-- The argument has one shared value. At each reading the caller
-- may provide either nothing or evidence of being at the chosen
-- index. Pattern matching on that evidence needs no equality test.
module Cartesian.LocalTest where

open import Foundation
open import Cartesian.Faces using (var)
open import Cartesian.Uniform using (generic)
open import Cartesian.Decision using (Decide)
open import Cartesian.Pointed hiding (module Change)
open import Cartesian.ProbeTypes using (Hom; module Model)
open import Cartesian.Observed using (module AtProbe)
open import Cartesian.Monodromy using (Fixed)
import Cartesian.Monodromy as Loops
open import Cartesian.Slice using (Displayed; module Products)
open import Cartesian.ProgramKan using (module Theorem)
open import Cartesian.OpenProducts using (module Reindex)
open import Cartesian.Container using (IsSet)
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules)

private
  variable
    J X : Set
    i j : Level

spot : {J : Set} → J → Type J lzero
spot α = ⊤ , λ β _ → reset (⊤ ⊎ (α ≡ β)) (inl tt)

module Inspect (M : Rules) {V} (eq : Decide V) where
  open Model M eq using (Env; Rows)
  open Loops.For M eq using (module AtType)

  -- The detector itself passes all raw box tests.
  admissible : ∀ {X} (α : Env X) → AtType.All (spot α)
  admissible α = AtType.from-loops (spot α) λ β _ p y →
    cong (λ q → subst (snd (forget (spot α)) β) q y) (unique p)
    where
      unique : ∀ {x y : ⊤} (p : x ≡ y) → p ≡ refl
      unique refl = refl

  module Read {X i} (C : Type (Env X) i) (all : AtType.All C) where
    H = snd (forget C)
    open AtProbe M eq (forget C) using (realize)

    -- A global table supplies a visible reading, even when the
    -- probe has infinitely many names.
    global : ∀ α z (p : z ≡ z) (t : Rows (forget C) generic z) →
             subst (H α) p (t α) ≡ t α
    global α z p t with realize generic α z t
    ... | g , e = subst (λ u → subst (H α) p u ≡ u) e (AtType.necessary C all α z p g)

    module Retract {j} {Z : Set j} (K : Z → Set j) (α : Env X)
        (f : Z → fst C) (put : ∀ z → K z → Rows (forget C) generic (f z))
        (get : ∀ z → H α (f z) → K z)
        (round : ∀ z v → get z (put z v α) ≡ v) where
      private
        swap : ∀ {z w} (p : z ≡ w) v →
               subst K p (get z v) ≡ get w (subst (H α) (cong f p) v)
        swap refl v = refl
      fixes : Fixed K
      fixes z p v = trans (cong (subst K p) (sym (round z v))) (trans (swap p (put z v α))
        (trans (cong (get z) (global α (f z) (cong f p) (put z v))) (round z v)))

  module Test (S : Signature) (s : IsSet (Command S)) {X i j}
      (A : Type (Env X) i) (D : Family A j) where
    open Runtime M S s using (arrow)
    open Theorem M S s using (returned; leaf)
    module Change = Products.Substitute M S s eq A D using (module Along)
    H = snd (forget A)
    K = snd (data-at A D)

    module Mark (α : Env X) (x : fst A) (u : H α x) where
      B = spot α

      pick : ∀ β → ⊤ ⊎ (α ≡ β) → H β x
      pick β (inl _) = point A β x
      pick .α (inr refl) = u

      send : Hom (forget B) (forget A)
      send = (λ _ → x) , λ β _ → pick β

      D′ = Reindex.family id A B send D
      F = product B D′
      G = arrow B D′
      module Along = Change.Along var B send using (pure; protected)

      put : ∀ z → K α x u z → ∀ β (w : ⊤ ⊎ (α ≡ β)) → K β x (pick β w) z
      put z v β (inl _) = basepoint (snd D β x (point A β x) z)
      put z v .α (inr refl) = v

      pure : AtType.All F → Fixed (K α x u)
      pure h = Read.Retract.fixes F h (K α x u) α (λ z _ → z)
        (λ z v β _ → put z v β) (λ z f → f tt (inr refl)) (λ _ _ → refl)
      protected : AtType.All G → Fixed (K α x u)
      protected h = Read.Retract.fixes G h (K α x u) α (λ z _ → returned , λ _ → z)
        (λ z v β _ w _ → put z v β w) (λ z f → f tt (inr refl) leaf) (λ _ _ → refl)

    Pure Protected : Set (i ⊔ lsuc j)
    Pure = ∀ α x u → AtType.All (Mark.F α x u)
    Protected = ∀ α x u → AtType.All (Mark.G α x u)

    pure : Displayed A D → Pure
    pure d α x u = Mark.Along.pure α x u d
    protected : Displayed A D → Protected
    protected d α x u = Mark.Along.protected α x u d
    from-pure : Pure → Displayed A D
    from-pure h α x u = Mark.pure α x u (h α x u)
    from-protected : Protected → Displayed A D
    from-protected h α x u = Mark.protected α x u (h α x u)
