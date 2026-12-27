{-# OPTIONS --safe --without-K #-}

-- Separate the coherence of the pure dependent products from the
-- passage to unbounded execution. Neither the limit nor any law of
-- this module requires that application separate functions.
module Cartesian.FiniteArrow where

open import Foundation
open import Cartesian.Faces using (act-dim; Dim)
open import Cartesian.Uniform
open import Cartesian.Container using (IsSet)
open import Cartesian.Dependent using (Family; Arrow; push)
open import Cartesian.RuntimeArrow using (module Runtime)
open import Cartesian.Inverse using (System; level; down; module Limit)
open import Cartesian.Kripke using (AtDim; at-dim; one; _∙_; arrow; hit)
import Cartesian.Higher as H
open import PathRules using (Rules)
open import Task.Tree using (Signature; Command)

-- Chains of arbitrary length. A single step may identify names or
-- specialize to an endpoint. Keep the chosen action of every step.
data Route {X} : (w : World X) → Coord w → (v : World X) → Coord v → Set₁ where
  nil : ∀ {w t} → Route w t w t
  snoc : ∀ {w v z t u s} → Route w t v u → AtDim {w = v} {z} u s → Route w t z s

module Action {X} where
  run : ∀ {i} (L : Line X i) {w t v u} → Route w t v u → El L w t → El L v u
  run L nil a = a
  run L (snoc r f) a = res L (arrow f) (hit f) (run L r a)

  single : ∀ {w v : World X} {t u} → Route w t v u → AtDim {w = w} {v} t u
  single {t = t} nil = one t
  single (snoc r f) = single r ∙ f

  reduce : ∀ {i} (L : Line X i) → Laws L → ∀ {w t v u} (r : Route w t v u) (a : El L w t) →
           run L r a ≡ res L (arrow (single r)) (hit (single r)) a
  reduce L law nil a = sym (unit law _ _ a)
  reduce L law (snoc r f) a =
    trans (cong (res L (arrow f) (hit f)) (reduce L law r a))
          (comp law (arrow (single r)) (arrow f) (hit (single r)) (hit f) a)

module Programs (R : Rules) (S : Signature) (commands : IsSet (Command S))
                {X i j} {A : Line X i} (B : Family A j)
                {k} (D : System X k) where
  module T = Runtime R S commands B
  module F = Limit R D
  open F using (Cone; part; edge; object; ext)
  open Action {X}

  -- Connect each finite pure function object to the actual finite
  -- observations. Nothing in this data refers to an infinite trace.
  record Evaluation : Set (lsuc (i ⊔ j ⊔ k)) where
    field
      call : ∀ n w t → El (level D n) w t → Arrow (T.stage n) w t
      forget : ∀ n w t a x →
        T.drop n (call (suc n) w t a x) ≡ call n w t (apply (down D n) w refl a) x
      moves : ∀ n {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u)
              a {x y} (p : res A f e x ≡ y) →
        push (T.stage n) f e p (call n w t a x) ≡ call n v u (res (level D n) f e a) y
  open Evaluation public

  module Apply (E : Evaluation) where
    app : ∀ w t → Cone w t → Arrow T.computation w t
    T.observe (app w t a x) n = call E n w t (part a n) x
    T.truncate (app w t a x) n =
      trans (forget E n w t (part a (suc n)) x) (cong (λ h → call E n w t h x) (edge a n))

    commutes : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u)
               a {x y} (p : res A f e x ≡ y) →
      push T.computation f e p (app w t a x) ≡ app v u (res object f e a) y
    commutes f e a p = T.Equality.ext λ n → moves E n f e (part a n) p

  module Structure (law : ∀ n → Laws (level D n)) (K : F.Fillings) where
    laws = F.laws law
    whole : Kan object
    whole = F.kan K

    module Along {w t v u} (r : Route w t v u) (a : Cone w t) where
      many = run object r a
      once = res object (arrow (single r)) (hit (single r)) a

      at-depth : ∀ n → part many n ≡ run (level D n) r (part a n)
      at-depth n = project r a
        where
          project : ∀ {w t v u} (s : Route w t v u) (b : Cone w t) →
            part (run object s b) n ≡ run (level D n) s (part b n)
          project nil b = refl
          project (snoc s f) b = cong (res (level D n) (arrow f) (hit f)) (project s b)

      -- An equality always exists if we are free to realign the
      -- component paths. It need not realize a prescribed comparison.
      collapse : many ≡ once
      collapse = ext λ n → trans (at-depth n) (reduce (level D n) (law n) r (part a n))

      module C = F.Coherence v u
      comparison : C.Boundary 1
      comparison = C.origin , many , once
      code : H.Iso (many ≡ once) (H.Thread (C.diagram 1 comparison))
      code = C.classify 1 comparison

      -- Realize the exact specified comparison, not an adjustment of it.
      realize : ∀ z n → cong (λ b → part b n) (H.decode code z) ≡ H.part z n
      realize = C.exact {many} {once}

      -- The boundary here uses the two whole comparisons (for example
      -- the two orders of reducing three successive restrictions).
      square : (p q : many ≡ once) →
        H.Iso (p ≡ q) (H.Thread (C.diagram 2 (comparison , p , q)))
      square p q = C.classify 2 (comparison , p , q)
