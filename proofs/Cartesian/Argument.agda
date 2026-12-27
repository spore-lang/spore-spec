{-# OPTIONS --safe --without-K #-}

-- The path witnessing the return to an open argument must itself be
-- respected. Repair a comparison by extending one loop along the
-- backward fill, without deciding equality of dimension expressions.
module Cartesian.Argument where

open import Foundation
open import PathRules using (Rules; module Derived)
open import Cartesian.Coherence using (Lifts; module Functions)
open import Cartesian.Faces
open import Cartesian.Filling using (Box)
open import Cartesian.Uniform
open import Cartesian.Dependent
open Box

private
  variable
    i : Level
    X : Set
    A : Set i

  right : ∀ {x y : A} (p : x ≡ y) → trans p refl ≡ p
  right refl = refl

  cancel : ∀ {x y z : A} (p q : x ≡ y) (e : y ≡ z) → trans p e ≡ trans q e → p ≡ q
  cancel p q refl h = trans (sym (right p)) (trans h (right q))

  conjugate : ∀ {x y : A} (p : x ≡ y) (e : x ≡ x) →
              Σ (y ≡ y) λ q → trans p q ≡ trans e p
  conjugate refl e = e , sym (right e)

  -- Being homotopic to the identity suffices. No computation rule
  -- for the endpoint witness, and no uniqueness of paths in A.
  onto : (f : A → A) (h : ∀ x → f x ≡ x) → Lifts f
  onto f h x p = q , cancel (cong f q) p (h x) (trans (slide q) eq)
    where
      q = fst (conjugate (h x) p)
      eq = snd (conjugate (h x) p)
      slide : ∀ {y} (u : x ≡ y) → trans (cong f u) (h y) ≡ trans (h x) u
      slide refl = sym (right (h x))

  repair : ∀ {x y z : A} (h : x ≡ y) (q : y ≡ z) (p : x ≡ z) →
           Σ (y ≡ y) λ l → trans (trans h l) q ≡ p
  repair refl refl p = p , right p

-- The same repair works with any local transport back to the target.
-- No proof that the original naturality paths already commute with
-- the return path is needed.
module Align {j i} {I : Set j} {F : I → Set i} (s : I)
             (travel : F s → (t : I) → F t) (returns : ∀ x → travel x s ≡ x)
             (x : F s) {z : F s} (h : z ≡ travel x s) (p : z ≡ x) where
  private
    difference = repair h (returns x) p
    loop = onto (λ y → travel y s) returns x (fst difference)

  post : ∀ t → travel x t ≡ travel x t
  post t = cong (λ y → travel y t) (fst loop)

  triangle : trans (trans h (post s)) (returns x) ≡ p
  triangle = trans (cong (λ l → trans (trans h l) (returns x)) (snd loop)) (snd difference)

module Point (R : Rules) {X i} {A : Line X i} (law : Laws A)
             (K : Kan A) (w : World X) (H : Kan (reindex (env w) A))
             (stable : Preserves (restriction (env w) A) K H) where
  open Functions R using (module Paths)
  open Derived R using (funext)
  private
    δ = env w
    V = Names w
    shift = fst (Paths.realize (var · δ) (λ j → id-dim (δ j)))
    computes = snd (Paths.realize (var · δ) (λ j → id-dim (δ j)))

    undo : ∀ t → El A (pull δ generic) t → El A w t
    undo t = subst (λ σ → El A (world V σ) t) shift

    recover : ∀ t (x : El A w t) →
              undo t (res A (Local.under R law w t x generic) (id-dim t) x) ≡ x
    recover t x = trans (under shift) (trans (cong (λ q → res A (move var q) (id-dim t) x)
                                           (funext computes)) (unit law w t x))
      where
        under : ∀ {σ} (e : (var · δ) ≡ σ) →
          subst (λ ψ → El A (world V ψ) t) e
            (res A (Local.under R law w t x generic) (id-dim t) x) ≡
          res A (move var (Paths.point (var · δ) e)) (id-dim t) x
        under refl = refl

  travel : ∀ s → El A w s → ∀ t → El A w t
  travel s x t = undo t (fill (H (Local.input R law w s x)) generic t)

  returns : ∀ s x → travel s x s ≡ x
  returns (end b) x = trans (cong (undo _) (same (H (Local.input R law w (end b) x)) generic)) (recover _ x)
  returns (var j) x = trans (cong (undo _) (same (H (Local.input R law w (var j) x)) generic)) (recover _ x)

  match : ∀ {s} (x : Input A s) →
          Matches (restriction δ A) x (Local.input R law w (start s w) (cap (box x w)))
  caps (match {end b} x) v = sym (base-res x (move (env v) (λ _ → refl)))
  caps (match {var j} x) v = sym (base-res x (move (env v) (λ _ → refl)))
  walls (match x) v e ()

  agrees : ∀ {s} (x : Input A s) t → travel (start s w) (cap (box x w)) t ≡ fill (K x) w t
  agrees x t = trans (cong (undo t) (sym (stable (match x) generic refl)))
                     (trans (cong (undo t) (sym (natural (K x) (Local.under R law w t (fill (K x) w t) generic)
                                                          (id-dim t)))) (recover t (fill (K x) w t)))

  -- Extend a loop at the target to a pointwise loop of the *chosen*
  -- backward section. The local and global fills need only agree.
  extend-loop : ∀ {s} (x : Input A s) (p : fill (K x) w (start s w) ≡ fill (K x) w (start s w)) →
    Σ (∀ t → fill (K x) w t ≡ fill (K x) w t) λ l → l (start s w) ≡ p
  extend-loop {s} x = lift-at (fill (K x) w) (funext (agrees x))
    where
      r = start s w
      z = cap (box x w)
      lift-at : ∀ (a : (t : Coord w) → El A w t) → travel r z ≡ a →
                (p : a r ≡ a r) → Σ (∀ t → a t ≡ a t) λ l → l r ≡ p
      lift-at .(travel r z) refl p =
        (λ t → cong (λ y → travel r y t) (fst h)) , snd h
        where h = onto (λ y → travel r y r) (returns r) z p

-- The assumptions are on the original domain alone, including
-- independent filling after pullback to the names of a world.
record Domain {X i} (A : Line X i) : Set (lsuc i) where
  field
    law : Laws A
    K : Kan A
    local : ∀ w → Kan (reindex (env w) A)
    stable : ∀ w → Preserves (restriction (env w) A) K (local w)

module Correct (R : Rules) {X i} {A : Line X i} (D : Domain A) where
  open Domain D
  module AtWorld (w : World X) = Point R law K w (local w) (stable w)

  module CompareAt {s} (x : Input A s) (w : World X) {z : El A w (start s w)}
                   (h : z ≡ fill (K x) w (start s w)) (p : z ≡ cap (box x w)) where
    adjust = repair h (same (K x) w) p
    loops = AtWorld.extend-loop w x (fst adjust)

    post : ∀ t → fill (K x) w t ≡ fill (K x) w t
    post = fst loops
    triangle : trans (trans h (post (start s w))) (same (K x) w) ≡ p
    triangle = trans (cong (λ l → trans (trans h l) (same (K x) w)) (snd loops)) (snd adjust)

  module Fix {s} (x : Input A s) {w v} (f : w ⇒ v) where
    e = at-source f s
    p = trans (cong (res A f e) (same (K x) w)) (base-res x f)
    module C = CompareAt x v (natural (K x) f e) p
    corrected : ∀ {t u} (d : act-dim (ren f) t ≡ u) →
                res A f d (fill (K x) w t) ≡ fill (K x) v u
    corrected {u = u} d = trans (natural (K x) f d) (C.post u)

  -- Change only the naturality proof of an empty filler. All values,
  -- wall computations and the specified cap path stay literally the same.
  aligned : Kan A
  fill (aligned b) = fill (K b)
  same (aligned b) = same (K b)
  on-wall (aligned b) = on-wall (K b)
  natural (aligned {φ = surface (const false)} b) = Fix.corrected b
  natural (aligned b) = natural (K b)

  module Application {j} {B : Family A j} (L : ∀ a → Kan (along B a))
                     {r φ} (b : Boundary B r φ) (s : Dim X) (x : Input A s) where
    module O = Open aligned L b s x
    coherent : O.Triangle
    coherent f = Fix.C.triangle x f
    natural-result = O.restrict-result coherent
