{-# OPTIONS --safe --without-K #-}

-- A concrete instance for an arbitrary displayed payload. At each
-- finite depth use the universal query at each generator. Construct
-- the tower of these pure products and relate its limit to programs.
module Cartesian.GenericArrow where

open import Foundation
open import Cartesian.Faces using (Dim; act-dim)
open import Cartesian.Uniform hiding (back)
open import Cartesian.Context
open import Cartesian.Dependent using (Family; push)
open import Cartesian.Kripke using (module Assemble; Product; at-dim; one; _∙_; hit; arrow)
open import Cartesian.Reversible using (module LawsOver)
open import Cartesian.Generic using (Generators; module Represent)
open import Cartesian.Container using (IsSet)
open import Cartesian.Coherence using (Lifts; module Functions)
open import Cartesian.RuntimeArrow using (module Runtime)
open import Cartesian.Exponential using (module Guard; module Substitution)
open import Cartesian.Inverse using (System; level; down; loops; square)
open import Cartesian.FiniteArrow using (module Programs; Route; module Action)
import Cartesian.Higher as H
open import Cartesian.Filling using (Box)
open import PathRules using (Rules; module Derived)
open import Task.Tree using (Signature; Command)
open Box

private
  variable
    i j k : Level

-- A loop of a dependent function can be lifted pointwise. Retain the
-- requested loop, not just equality between its endpoints.
module Pointwise (R : Rules) {i j k} {I : Set k} {P : I → Set i} {Q : I → Set j}
                 (f : ∀ l → P l → Q l) where
  open Functions R using (module Paths)
  forget : (∀ l → P l) → ∀ l → Q l
  forget z l = f l (z l)

  lift : (∀ l → Lifts (f l)) → Lifts forget
  lift h z p = fst chosen , Paths.unique (forget z) _ _ result
    where
      one-at : ∀ l → Σ (z l ≡ z l) λ q → cong (f l) q ≡ Paths.point (forget z) p l
      one-at l = h l (z l) (Paths.point (forget z) p l)
      chosen = Paths.realize z (λ l → fst (one-at l))
      at : ∀ {y} (e : z ≡ y) l →
           Paths.point (forget z) (cong forget e) l ≡ cong (f l) (Paths.point z e l)
      at refl l = refl
      result : ∀ l → Paths.point (forget z) (cong forget (fst chosen)) l ≡ Paths.point (forget z) p l
      result l = trans (at (fst chosen) l)
        (trans (cong (cong (f l)) (snd chosen l)) (snd (one-at l)))

module Build (R : Rules) (S : Signature) (commands : IsSet (Command S))
             {X i j k} {A : Line X i} (law : Laws A) (D : Transport A)
             (G : Generators A k) {B : Family A j} (displayed : LawsOver.Displayed law B) where
  open Generators G
  open Derived R using (funext)
  module T = Runtime R S commands B
  module Out = LawsOver.Guarded law R S commands displayed
  module Fin (n : ℕ) = Represent R law G (Out.finite n)
  module All = Represent R law G Out.full
  module Guarded = Guard R S commands law D B
  open Over D

  system : System X (k ⊔ j)
  level system = Fin.functions
  apply (down system n) w refl z l = T.drop n (z l)
  square system n {w} {v} f {t} {u} e z = funext compare
    where
      compare : ∀ l → T.drop n (res (Fin.functions (suc n)) f {t} e z l) ≡
                      res (Fin.functions n) f {t} e (λ u → T.drop n (z u)) l
      compare l =
        let r = locate w t (top v u l) (at-dim f e ∙ leg v u l)
            h = snd r
        in T.square n (map-w h) (aim h) (value h) (z (fst r))
  loops system n w t =
    Pointwise.lift R (λ l → T.drop n {cube (top w t l)} {target (top w t l)} {arg (top w t l)})
      (λ l → T.lift n _ _ _)

  module P = Programs R S commands B system
  module F = P.F
  evaluation : P.Evaluation
  P.call evaluation n = Product.call (Fin.represent n)
  P.forget evaluation n w t a x =
    let r = locate w t (point w t x) (one t)
        h = snd r
    in T.square n (map-w h) (aim h) (value h) (a (fst r))
  P.moves evaluation n = Product.commutes (Fin.represent n)

  -- An element is a compatible family of finite programs. It can be
  -- exposed at each generator as the very same runtime trace.
  expand : ∀ {w t} → F.Cone w t → All.Code w t
  T.observe (expand a l) n = F.part a n l
  T.truncate (expand a l) n = cong (λ z → z l) (F.edge a n)

  collect : ∀ {w t} → All.Code w t → F.Cone w t
  F.part (collect a) n l = T.observe (a l) n
  F.edge (collect a) n = funext λ l → T.truncate (a l) n

  back : ∀ {w t} (a : F.Cone w t) → collect (expand a) ≡ a
  back a = F.ext λ _ → refl

  forth : ∀ {w t} (a : All.Code w t) → expand (collect a) ≡ a
  forth a = funext λ l → T.Equality.ext λ n → refl

  module Full (w : World X) (t : Coord w) where
    representation : H.Iso (All.Code w t) (F.Cone w t)
    representation = H.iso collect expand forth back
    module C = F.Coherence w t
    open H.Cells R (All.Code w t) C.seq (H.compose representation C.rep) public

  -- Even after an arbitrarily long route, a new argument gives an
  -- ordinary query. Factorizations are compared over its composite.
  module Query {w t v u} (r : Route w t v u) (g : All.Code w t) (x : El A v u) where
    open Action {X}
    module Q = All.Choices g (point v u x) (single r)
    open Q public using (compare; module Act)
    answer-at : Product.call All.represent v u (run All.functions r g) x ≡ Q.response Q.Q.center
    answer-at = trans (cong (λ z → Product.call All.represent v u z x) (reduce All.functions All.laws r g))
      (trans (All.again (single r) g (point v u x) (one u))
             (cong (All.eval g (point v u x)) (Cartesian.Kripke.Category.right R (single r))))

  module Use = P.Apply evaluation
  evaluates : ∀ w t (a : F.Cone w t) x →
    Use.app w t a x ≡ Product.call All.represent w t (expand a) x
  evaluates w t a x = T.Equality.ext λ n → refl

  -- Keep this calculation independent of how a finite stage is filled.
  module Same = Compare D D stay

  module Stages (ops : ∀ n → Filling (T.stage n))
                (coherent : ∀ n → Same.Preserved (Guarded.down n) (ops (suc n)) (ops n)) where
    module Stage (n : ℕ) where
      module Read = Product (Fin.represent n)
      module Compute = Solve (ops n)
      module FillAt = Assemble (Fin.represent n) Compute.solution
      data-at : ∀ {r φ} → Tube (Fin.functions n) r φ → Data (T.stage n) every r φ
      data-at b = Compute.evaluated (Read.boundary b)

    preserve : ∀ n → Preserves (down system n) (Stage.FillAt.kan (suc n)) (Stage.FillAt.kan n)
    preserve n {r} {b = b} {c} m w {t} refl = funext λ l → compare (top w t l)
      where
        p = Stage.data-at (suc n) b
        q = Stage.data-at n c

        module C = Compare D D stay
        matched : C.Match (Guarded.down n) p q
        C.include matched a h = h
        C.bottom matched a h =
          let v = cube a
              x = travel D a (start r v)
          in trans (P.forget evaluation n v _ (cap (box b v)) x)
             (cong (λ z → P.call evaluation n v _ z x) (caps m v))
        C.side matched a h {t} refl r s =
          let v = cube a
              x = travel D a t
          in trans (P.forget evaluation n v t (wall (box b v) t r) x)
             (cong (λ z → P.call evaluation n v t z x) (walls m v refl r s))

        align : ∀ {v u x y} (e : x ≡ y) (z : T.View (suc n) v u x) (z′ : T.View n v u x) →
          T.drop n z ≡ z′ →
          T.drop n (subst (T.View (suc n) v u) e z) ≡ subst (T.View n v u) e z′
        align refl z z′ h = h

        compare : ∀ (a : Point A) →
          T.drop n (subst (T.View (suc n) (cube a) (target a)) (returns D a)
                     (answer (ops (suc n)) p a tt (target a))) ≡
          subst (T.View n (cube a) (target a)) (returns D a) (answer (ops n) q a tt (target a))
        compare a = align {cube a} {target a} (returns D a) _ _ (coherent n matched a tt {target a} refl)

    finite : F.Fillings
    F.K finite = Stage.FillAt.kan
    F.forget finite = preserve

  module Fill (K : Filling B) (stable : Compare.Preserved D D stay Guarded.unchanged K K) where
    module L = Guarded.Lift K stable
    finite : F.Fillings
    finite = Stages.finite L.finite L.coherent

    whole : Kan F.object
    whole = F.kan finite

    direct : Kan All.functions
    direct = L.Pi.kan All.represent
