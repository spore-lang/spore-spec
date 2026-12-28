{-# OPTIONS --safe --without-K #-}

-- Fix the whole control tree at each shared input. Then the only
-- unknowns are pure answers at its return positions. The new input
-- is a dependent pair, including every path of both components.
module Cartesian.ReturnProduct where

open import Foundation
open import Cartesian.Faces using (Dim; act-dim; _·_)
open import Cartesian.Uniform
open import Cartesian.Higher using (iso; encode)
open import Cartesian.Container using (IsSet; module SetRules)
open import Cartesian.Decision using (Decide)
open import Cartesian.Presentation using (Equivalent; cells; commuting; module From; module To;
                                         module Retract; module SquareOf; Map; at; carries)
open import Cartesian.Bundle using (module Sum; module Compare)
open import Cartesian.Leaves using (module Control)
open import Cartesian.ProbeTypes using (Code; family; pi; module Model)
open import Cartesian.ProbeFamily using (at-family)
open import Cartesian.ProbeArrow using (module Interpretation)
open import Task.Tree using (Signature; Command; Reply)
open import Cartesian.Command using () renaming (module Once to Single)
open import PathRules using (Rules; module Derived)

private
  variable
    i j : Level
    J : Set

-- Ordinary pure dependent product over (x , l).
inputs : (A : Code J i) → (fst A → Set) → Code J i
inputs (Z , H) P = Σ Z P , λ α a → H α (fst a)

answers : (A : Code J i) → family A j → (P : fst A → Set) → family (inputs A P) j
answers A (B , K) P = (B ∘ fst) , λ α a → K α (fst a)

product : (A : Code J i) → family A j → (fst A → Set) → Code J (i ⊔ j)
product A D P = pi (inputs A P) (answers A D P)

module Probes (R : Rules) {U} (eq : Decide U) where
  open Model R eq using (Env; sub-probe; pull-code; module Realize; module Reindex)
  open Derived R using (funext)

  module Pure {X i j} (A : Code (Env X) i) (D : family A j) where
    object : (fst A → Set) → Line X (i ⊔ j)
    object P = Realize.object (product A D P)

    -- Map slots contravariantly, without a naturality premise.
    arrange : ∀ {P Q} → (∀ x → Q x → P x) → Map (object P) (object Q)
    at (arrange f) w t (g , u) = (λ a → g (fst a , f (fst a) (snd a))) ,
                                      λ ρ a → u ρ (fst a , f (fst a) (snd a))
    carries (arrange {P} {Q} f) m p (g , u) = cong ((λ a → g (pick a)) ,_)
      (funext λ ρ → step (sub-probe m ρ) (u (ρ · ren m)))
      where
        pick : Σ (fst A) Q → Σ (fst A) P
        pick (x , q) = x , f x q
        step : ∀ {α β} (e : α ≡ β) (h : snd (product A D P) α g) →
          subst (λ γ → snd (product A D Q) γ (λ a → g (pick a))) e (λ a → h (pick a)) ≡
            (λ a → subst (λ γ → snd (product A D P) γ g) e h (pick a))
        step refl h = refl

    retract : ∀ {P Q} (put : ∀ x → P x → Q x) (get : ∀ x → Q x → P x)
              (back : ∀ x l → get x (put x l) ≡ l) → Kan (object Q) → Kan (object P)
    retract {P} {Q} put get back = Retract.transfer (arrange get) (arrange put) round
      where
        run : (∀ x → P x → P x) → Map (object P) (object P)
        run = arrange
        round : ∀ w t a → at (arrange put) w t (at (arrange get) w t a) ≡ a
        round w t a = cong (λ k → at (run k) w t a) (funext λ x → funext (back x))

  module For (S : Signature) (commands : IsSet (Command S)) where
    open Control R S commands using (Tree; Leaf; discrete-tree)
    open Interpretation R S commands using (arrow)

    module AtType {X i j} (A : Code (Env X) i) (D : family A j) where
      Shapes = fst A → Tree
      small : IsSet Shapes
      small = SetRules.pi R (λ _ → discrete-tree)
      L = Realize.object (arrow A D)
      PureAt : Shapes → Line X (i ⊔ j)
      PureAt s = Pure.object A D (Leaf ∘ s)
      module Parts = Sum PureAt using (total; whole; module Reflect)

      module Split (g : fst (arrow A D)) where
          s = λ x → fst (g x)
          B = product A D (Leaf ∘ s)
          k : fst B
          k (x , l) = snd (g x) l
          move-at : ∀ {α β} (p : α ≡ β) (u : snd (arrow A D) α g) →
            (λ (a : Σ (fst A) (Leaf ∘ s)) v → subst (λ γ → snd (arrow A D) γ g) p u (fst a) v (snd a)) ≡
            subst (λ γ → snd B γ k) p (λ a v → u (fst a) v (snd a))
          move-at refl u = refl

      rep : Equivalent L Parts.total
      cells rep w t = iso
        (λ (g , h) → (λ x → fst (g x)) , (λ a → snd (g (fst a)) (snd a)) ,
          λ ρ a u → h ρ (fst a) u (snd a))
        (λ (s , g , h) → (λ x → s x , λ l → g (x , l)) , λ ρ x u l → h ρ (x , l) u)
        (λ _ → refl) (λ _ → refl)
      commuting rep f e (g , h) = cong (s ,_) (cong (k ,_)
        (funext λ ρ → move-at (sub-probe f ρ) (h (ρ · ren f))))
        where open Split g

      -- The two implications already hold before changing the
      -- ambient context. No requirement that a leaf be inhabited.
      whole : (∀ s → Kan (PureAt s)) → Kan L
      whole K = From.transfer rep (Parts.whole small K)

      reflect : Kan L → ∀ s → Kan (PureAt s)
      reflect K s = Parts.Reflect.reflect s small (To.transfer rep K)

    module Across {X Y i j} (δ : X → Dim Y) (A : Code (Env X) i) (D : family A j) where
      module L = AtType A D using (Shapes; small; L; PureAt; module Split; rep; whole)
      module N = AtType (pull-code δ A) (at-family (λ ρ → ρ · δ) A D)
        using (small; L; PureAt; rep; whole)
      module F = Reindex δ (arrow A D) using (conversion; module Row)

      each : ∀ s → Change (sub δ) (L.PureAt s) (N.PureAt s)
      each s = Reindex.conversion δ (product A D (Leaf ∘ s))
      module All = Compare L.PureAt N.PureAt (sub δ) id each using (conversion; whole)

      square : ∀ w {t u} (e : t ≡ u) a →
        apply All.conversion w e (encode (cells L.rep (pull δ w) t) a) ≡
        encode (cells N.rep w u) (apply F.conversion w e a)
      square w e (g , h) = cong (s ,_) (cong (k ,_)
        (funext λ ρ → sym (move-at (F.Row.align g w ρ) (h ρ))))
        where open L.Split g

      module Transfer = SquareOf L.rep N.rep F.conversion All.conversion square using (preserves)
      stable : ∀ (K : ∀ s → Kan (L.PureAt s)) (H : ∀ s → Kan (N.PureAt s)) →
        (∀ s → Preserves (each s) (K s) (H s)) →
        Preserves F.conversion (L.whole K) (N.whole H)
      stable K H p = Transfer.preserves {Sum.whole L.PureAt L.small K} {Sum.whole N.PureAt N.small H}
        (All.whole L.small N.small K H p)

    -- One request followed immediately by return includes every
    -- reply as a leaf. No reply needs to be chosen to form the tree.
    module Once = Single R S commands using (ask; include; reply)

    module Replies {X i j} (A : Code (Env X) i) (D : family A j) where
      reply-product : Kan (AtType.L A D) → ∀ (q : fst A → Command S) →
        Kan (Pure.object A D (Reply S ∘ q))
      reply-product K q = Pure.retract A D (λ x → Once.include (q x)) (λ x → Once.reply (q x))
        (λ _ _ → refl) (AtType.reflect A D K (Once.ask ∘ q))

  -- Requiring all protocols is equivalent to requiring pure
  -- products for every small family of slots indexed through a set.
  module AllProtocols {X i j} (A : Code (Env X) i) (D : family A j) where
    Arrows = ∀ S (s : IsSet (Command S)) → Kan (For.AtType.L S s A D)
    Products = ∀ (S : Signature) → IsSet (Command S) → ∀ (q : fst A → Command S) →
      Kan (Pure.object A D (Reply S ∘ q))

    sufficient : Products → Arrows
    sufficient K S s = For.AtType.whole S s A D
      (K (Task.Tree.signature C.Tree C.Leaf) C.discrete-tree)
      where module C = Control R S s using (Tree; Leaf; discrete-tree)

    necessary : Arrows → Products
    necessary H S s = For.Replies.reply-product S s A D (H S s)
