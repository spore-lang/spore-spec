{-# OPTIONS --safe --without-K #-}

-- What extra evidence is needed if the sequence itself is treated as
-- an Agda record in one fibre? This is stronger than the guarded model,
-- whose equalities are indexed by observation depth.
module Cartesian.GuardedLimit where

open import Foundation
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules; module Derived)
open import Cartesian.Filling using (Box)
open import Cartesian.Uniform
open import Cartesian.Container using (IsSet)
open import Cartesian.Guarded using (Cut; module Model)
open Box

module Limit (R : Rules) (S : Signature) (commands : IsSet (Command S))
             {X i} {A : ℕ → Line X i} (down : ∀ n → Change fixed (A (suc n)) (A n))
             (sq : ∀ n → Square (down n)) where
  open Model R S commands
  module T = Time down
  open T.Cone

  all : Line X i
  El all = T.Cone
  res all = T.restrict-cone sq

  -- The paths in the second field need not be propositions.
  module Equality {w : World X} {t : Coord w} where
    Compatible : (∀ n → El (Stage n A) w t) → Set i
    Compatible x = ∀ n → apply (T.drop n) w refl (x (suc n)) ≡ x n

    required : {x y : T.Cone w t} (e : x ≡ y) →
               subst Compatible (cong observe e) (truncate x) ≡ truncate y
    required refl = refl

    enough : {x y : T.Cone w t} (e : observe x ≡ observe y) →
             subst Compatible e (truncate x) ≡ truncate y → x ≡ y
    enough {record { observe = x ; truncate = p }}
           {record { observe = .x ; truncate = .p }} refl refl = refl

  -- This sufficient condition is local to the set-valued corollary.
  -- None of Model.stage-kan, Time.coherent or Time.Limit needs it.
  module Sets (payload : ∀ n w t → IsSet (El (A n) w t))
              (K : ∀ n → Kan (A n))
              (law : ∀ n → Preserves (down n) (K (suc n)) (K n)) where
    private
      cut-path : ∀ {a b : Cut {i}} (p : a ≡ b) → p ≡ refl
      cut-path refl = refl

    separated : ∀ n w t → IsSet (El (Stage n A) w t)
    separated zero w t p q = trans (cut-path p) (sym (cut-path q))
    separated (suc n) w t =
      Node.sets {Y = λ s → El (choose (A n) (Stage n A) s) w t} R λ where
        done → payload n w t
        delay → separated n w t
        (request _) → separated n w t

    ext : ∀ {w t} {x y : T.Cone w t} → (∀ n → observe x n ≡ observe y n) → x ≡ y
    ext {w} {t} h = Equality.enough (Derived.funext R h)
                     (Derived.funext R (λ n → separated n w t _ _))

    module Diagram {r φ} (b : Tube all r φ) where
      stage : ∀ n → Tube (Stage n A) r φ
      cap (box (stage n) w) = observe (cap (box b w)) n
      wall (box (stage n) w) t p = observe (wall (box b w) t p) n
      attach (box (stage n) w) p = cong (λ a → observe a n) (attach (box b w) p)
      agree (box (stage n) w) t p q = cong (λ a → observe a n) (agree (box b w) t p q)
      base-res (stage n) f = cong (λ a → observe a n) (base-res b f)
      wall-res (stage n) f e p q = cong (λ a → observe a n) (wall-res b f e p q)

      matches : ∀ n → Matches (T.drop n) (stage (suc n)) (stage n)
      caps (matches n) w = truncate (cap (box b w)) n
      walls (matches n) w {t} refl p q = trans (truncate (wall (box b w) t p) n)
                                              (agree (box (stage n) w) t p q)

      module L = T.Limit K law stage matches

    kan : Kan all
    fill (kan b) = Diagram.L.solution b
    same (kan b) w = ext (Diagram.L.cap-law b w)
    on-wall (kan b) w t p = ext (Diagram.L.wall-law b w t p)
    natural (kan b) f e = ext (Diagram.L.natural-law b sq f e)
