{-# OPTIONS --safe --without-K #-}

-- A size-change certificate over any transitive descent relation.
-- A functional child may have no finite numerical rank. Accessibility
-- of each actual input suffices, even for off-diagonal matrices.
module Data.Structural where

open import Foundation
open import Data.Dickson using (Fin; first; more)
open import Data.WellFounded using (WF; Acc; below)
open import Data.Matrix using (Grade; unknown; weak; strong; Matrix; _∙_; entry)
import Data.Matrix as M
import Data.SizeChange as SCT
import Data.Descending as C

Transitive : ∀ {X : Set} → (X → X → Set) → Set
Transitive R = ∀ {x y z} → R y x → R z y → R z x

module Measure {X : Set} (R : X → X → Set) (join : Transitive R) where
  Holds : Grade → X → X → Set
  Holds unknown x y = ⊤
  Holds weak x y = x ≡ y
  Holds strong x y = R y x

  chain : ∀ a b {x y z} → Holds a x y → Holds b y z → Holds (M.through a b) x z
  chain unknown _ _ _ = tt
  chain weak _ refl q = q
  chain strong unknown _ _ = tt
  chain strong weak p refl = p
  chain strong strong p q = join p q

  private
    choose : ∀ a b {x y} → Holds a x y → Holds b x y → Holds (M.best a b) x y
    choose unknown _ _ q = q
    choose weak unknown p _ = p
    choose weak weak p _ = p
    choose weak strong _ q = q
    choose strong _ p _ = p

    greatest : ∀ {n x y} (f : Fin n → Grade) → (∀ i → Holds (f i) x y) → Holds (M.maximum f) x y
    greatest {zero} f p = tt
    greatest {suc n} {x} {y} f p = choose (f first) (M.maximum (f ∘ more)) {x} {y}
      (p first) (greatest {n} {x} {y} (f ∘ more) (λ i → p (more i)))

  module Width (n : ℕ) where
    Vec = Fin n → X

    Realizes : Matrix n → Vec → Vec → Set
    Realizes A x y = ∀ i j → Holds (entry A i j) (x i) (y j)

    combine : ∀ A B {x y z} → Realizes A x y → Realizes B y z → Realizes (A ∙ B) x z
    combine A B {x} {y} {z} p q i k = subst (λ g → Holds g (x i) (z k)) (sym (M.compute A B i k))
      (greatest {n} {x i} {z k} (M.paths A B i k) λ j →
        chain (entry A i j) (entry B j k) {x i} {y j} {z k} (p i j) (q j k))

    Link : Matrix n → Vec → Vec → Set
    Link A y x = (∀ i → Acc R (y i)) × Realizes A x y

    -- An individual summary need not have a decreasing diagonal.
    -- Repeating just that summary produces an idempotent power.
    module Sound {Q : Set} (graph : SCT.Closure Q n) where
      open SCT.Closure graph

      private
        module Loop (q : Q) (A : Matrix n) (member : At A (edges q q)) where
          open SCT.Repetition graph q A member using (power; strict-power)
          open C.Blocks (Link A)

          summarize : ∀ k {x y} → repeat k y x → Link (power k) y x
          summarize zero p = p
          summarize (suc k) {x} {y} (z , (_ , p) , t) with summarize k {z} {y} t
          ... | a , h = a , combine A (power k) {x} {z} {y} p h

          strict : ∀ {g x y} → M.Fact g true → Holds g x y → R y x
          strict M.decrease h = h

          blocks : ∀ k → SCT.Strict (power k) → WF (repeat k)
          blocks k (i , h) x = below λ y p → go y (fst (summarize k {x} {y} p) i)
            where
            go : ∀ (z : Vec) → Acc R (z i) → Acc (repeat k) z
            go z (below f) = below λ w t →
              go w (f (w i) (strict h (snd (summarize k {z} {w} t) i i)))

          sound : WF (Link A)
          sound with strict-power
          ... | k , h = reduce k (blocks k h)

      Point = Q × Vec
      open C.Family Link

      Path : Point → Point → Set
      Path (h , y) (f , x) = Any (edges f h) y x

      concatenate : Transitive Path
      concatenate {f , x} {i , y} {h , z} (A , e , _ , p) (B , d , r , s) =
        A ∙ B , closed {f} {i} {h} e d , r , combine A B {x} {y} {z} p s

      private
        fixed : ∀ q → C.Finite Path (λ x → fst x ≡ q)
        fixed q = C.pullback (λ (p : Point) → snd p) same (λ _ → tt) (finite (edges q q) (Loop.sound q))
          where
          same : ∀ {x y : Point} → fst x ≡ q → fst y ≡ q → Path y x →
            Any (edges q q) (snd y) (snd x)
          same {f , x} {h , y} p r s rewrite p | r = s

        cover : ∀ qs → C.Finite Path (λ x → At (fst x) qs)
        cover [] = C.step λ _ ()
        cover (q ∷ qs) = C.restrict (λ where here → inl refl
                                             (there i) → inr i)
          (C.union (fixed q) (cover qs))

      well-founded : ∀ ns → (∀ q → At q ns) → WF Path
      well-founded ns listed = C.accessible {S = Path} {R = Path} concatenate id
        (C.restrict (λ {x} _ → listed (fst x)) (cover ns))
