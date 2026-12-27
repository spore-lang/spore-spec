{-# OPTIONS --safe --without-K #-}

-- Dependent application in an arbitrary ambient cube. A function acts on
-- an open argument, including after substitutions which first enable a
-- wall. No inverse to restriction of arguments is available or required.
module Cartesian.Dependent where

open import Foundation
open import Cartesian.Faces hiding (diagonal)
open import Cartesian.Uniform
open import Cartesian.Filling using (Box)
open import Cartesian.Container using (IsSet)
open import Cartesian.Coherence using (module Functions)
open import PathRules using (Rules; module Derived)
open Box

private
  variable
    X Y : Set
    i j : Level
    A : Line X i

Values : (A : Line X i) → Set (lsuc lzero ⊔ i)
Values A = (w : World _) (t : Coord w) → El A w t

Moves : (A : Line X i) → Values A → Set (lsuc lzero ⊔ i)
Moves A z = ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u) →
            res A f e (z w t) ≡ z v u

record Section (A : Line X i) : Set (lsuc i) where
  constructor section
  field
    val : Values A
    moves : Moves A val
open Section public

-- The dependency is on the value at the point, not on a choice of
-- extension through the interval. Restriction may act on the result.
record Family {X i} (A : Line X i) (j : Level) : Set (lsuc (i ⊔ j)) where
  field
    Fib : (w : World X) (t : Coord w) → El A w t → Set j
    push : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u)
           {x y} → res A f e x ≡ y → Fib w t x → Fib v u y

  along : Section A → Line X j
  El (along a) w t = Fib w t (val a w t)
  res (along a) f e = push f e (moves a f e)

  Arrow : (w : World X) → Coord w → Set (i ⊔ j)
  Arrow w t = (x : El A w t) → Fib w t x
open Family public

-- Naturality is an external law of the operation. Equality of the
-- witnesses of naturality is never used to compare functions.
record Boundary {X i j} {A : Line X i} (B : Family A j)
                (r : Dim X) (φ : Cof X) : Set (lsuc (i ⊔ j)) where
  field
    face : (w : World X) → Box (Arrow B w) (Side φ w) (start r w)
    lower : ∀ {w v} (f : w ⇒ v) {x y} (p : res A f (at-source f r) x ≡ y) →
            push B f (at-source f r) p (cap (face w) x) ≡ cap (face v) y
    sides : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u)
            {x y} (p : res A f e x ≡ y) h k →
            push B f e p (wall (face w) t h x) ≡ wall (face v) u k y

  evaluate : (a : Section A) → Tube (along B a) r φ
  cap (box (evaluate a) w) = cap (face w) (val a w _)
  wall (box (evaluate a) w) t h = wall (face w) t h (val a w t)
  attach (box (evaluate a) w) h = cong (λ g → g (val a w _)) (attach (face w) h)
  agree (box (evaluate a) w) t h k = cong (λ g → g (val a w t)) (agree (face w) t h k)
  base-res (evaluate a) f = lower f (moves a f _)
  wall-res (evaluate a) f e = sides f e (moves a f e)
open Boundary public

-- The empty box is the generalized input x : A(s), in all its restrictions.
Input : (A : Line X i) → Dim X → Set (lsuc i)
Input A s = Tube A s (surface (const false))

backward : (K : Kan A) → ∀ {s} → Input A s → Section A
val (backward K a) = fill (K a)
moves (backward K a) = natural (K a)

private
  dependent : ∀ {Z : Set i} (P : Z → Set j) (g : (z : Z) → P z)
              {x y} (p : x ≡ y) → subst P p (g x) ≡ g y
  dependent P g refl = refl

  adjust : ∀ {Z : Set i} (P : Z → Set j) {x y} (p : x ≡ y)
           {a : P x} (g : (z : Z) → P z) → a ≡ g x → subst P p a ≡ g y
  adjust P p g h = trans (cong (subst P p) h) (dependent P g p)

module Fill {X i j} {A : Line X i} {B : Family A j}
            (K : Kan A) (L : ∀ a → Kan (along B a))
            {r φ} (b : Boundary B r φ) where

  module Target (s : Dim X) (x : Input A s) where
    a = backward K x
    answer = L a (evaluate b a)

    result : ∀ w → Fib B w (start s w) (cap (box x w))
    result w = subst (Fib B w (start s w)) (same (K x) w) (fill answer w (start s w))

    wall-law : ∀ w h → result w ≡ wall (face b w) (start s w) h (cap (box x w))
    wall-law w h = adjust (Fib B w _) (same (K x) w) (wall (face b w) _ h)
                          (on-wall answer w _ h)

    -- Includes coincidence first obtained by contracting two names.
    diagonal : ∀ w (e : start r w ≡ start s w) →
               result w ≡ subst (Arrow B w) e (cap (face b w)) (cap (box x w))
    diagonal w e = adjust (Fib B w _) (same (K x) w)
      (subst (Arrow B w) e (cap (face b w)))
      (trans (after-diagonal answer s w e) (across e))
      where
        across : ∀ {t} (p : start r w ≡ t) →
                 subst (El (along B a) w) p (cap (box (evaluate b a) w)) ≡
                 subst (Arrow B w) p (cap (face b w)) (val a w t)
        across refl = refl

  same-law : ∀ (x : Input A r) w → Target.result r x w ≡ cap (face b w) (cap (box x w))
  same-law x w = Target.diagonal r x w refl

-- A square with specified horizontal paths. In higher fibres, comparing
-- only its four corners would not justify transport in the return type.
module SquareOver {i j k l} {U : Set i} {V : Set j} (P : U → Set k) (Q : V → Set l)
                  (f : U → V) (g : ∀ {u v} → f u ≡ v → P u → Q v) where
  close : ∀ {a b c d} (p : a ≡ b) (q : c ≡ d) (e : f a ≡ c) (h : f b ≡ d) →
          trans e q ≡ trans (cong f p) h →
          {u : P a} {v : Q c} → g e u ≡ v → g h (subst P p u) ≡ subst Q q v
  close refl refl refl .refl refl r = r

module Open {X i j} {A : Line X i} {B : Family A j}
            (K : Kan A) (L : ∀ a → Kan (along B a))
            {r φ} (b : Boundary B r φ) (s : Dim X) (x : Input A s) where
  open Fill.Target K L b s x

  Triangle : Set (lsuc lzero ⊔ i)
  Triangle = ∀ {w v} (f : w ⇒ v) →
    trans (moves a f (at-source f s)) (same (K x) v) ≡
    trans (cong (res A f (at-source f s)) (same (K x) w)) (base-res x f)

  sets : (∀ w t → IsSet (El A w t)) → Triangle
  sets d {v = v} f = d v _ _ _

  restrict-result : Triangle → ∀ {w v} (f : w ⇒ v) →
    push B f (at-source f s) (base-res x f) (result w) ≡ result v
  restrict-result tri {w} {v} f =
    SquareOver.close (Fib B w _) (Fib B v _) (res A f e) (push B f e)
      (same (K x) w) (same (K x) v) (moves a f e) (base-res x f)
      (tri f) (natural answer f e)
    where e = at-source f s

-- Compare independent choices of domain and codomain operations. The
-- source and target arguments may live in different ambient cubes.
module Compare {X Y i j k l} {d : Index X Y}
               {A : Line X i} {A′ : Line Y k}
               {B : Family A j} {B′ : Family A′ l}
               (f : Change d A A′)
               (g : ∀ w {t u} (e : link d w t u) {x y} →
                    apply f w e x ≡ y → Fib B (back d w) t x → Fib B′ w u y) where
  Related : Section A → Section A′ → Set _
  Related a a′ = ∀ w {t u} (e : link d w t u) →
    apply f w e (val a (back d w) t) ≡ val a′ w u

  move-result : ∀ {a a′} → Related a a′ → Change d (along B a) (along B′ a′)
  apply (move-result h) w e = g w e (h w e)

  module Boxes {r φ} (b : Boundary B r φ)
               (c : Boundary B′ (coord d r) (extent d φ)) where
    record Agree : Set (lsuc (i ⊔ j ⊔ k ⊔ l)) where
      field
        bottom : ∀ w {x y} (p : apply f w (source d r w) x ≡ y) →
                 g w (source d r w) p (cap (face b (back d w)) x) ≡ cap (face c w) y
        side : ∀ w {t u} (e : link d w t u) {x y} (p : apply f w e x ≡ y) h k →
               g w e p (wall (face b (back d w)) t h x) ≡ wall (face c w) u k y

      evaluated : ∀ {a a′} (h : Related a a′) →
                  Matches (move-result h) (evaluate b a) (evaluate c a′)
      caps (evaluated h) w = bottom w (h w _)
      walls (evaluated h) w e = side w e (h w e)

    module Again (K : Kan A) (K′ : Kan A′)
                 (L : ∀ a → Kan (along B a)) (L′ : ∀ a → Kan (along B′ a))
                 (s : Dim X) (x : Input A s) (y : Input A′ (coord d s)) where
      module U = Fill.Target K L b s x
      module V = Fill.Target K′ L′ c (coord d s) y

      commute : Agree → (h : Related U.a V.a) →
                Preserves (move-result h) (L U.a) (L′ V.a) → ∀ w
                (p : apply f w (source d s w) (cap (box x (back d w))) ≡ cap (box y w)) →
                trans (h w (source d s w)) (same (K′ y) w) ≡
                trans (cong (apply f w (source d s w)) (same (K x) (back d w))) p →
                g w (source d s w) p (U.result (back d w)) ≡ V.result w
      commute m h stable w p tri =
        SquareOver.close (Fib B (back d w) _) (Fib B′ w _) (apply f w e) (g w e)
          (same (K x) (back d w)) (same (K′ y) w) (h w e) p tri
          (stable (Agree.evaluated m h) w e)
        where e = source d s w

-- Every local x can be supplied as an open input by changing the
-- ambient cube to its names. No global extension of x is required.
module Local (R : Rules) {X i} {A : Line X i} (law : Laws A)
             (w : World X) (s : Coord w) (x : El A w s) where
  open Derived R using (funext)
  open Functions R using (module Paths)
  δ = env w

  under : ∀ v → w ⇒ pull δ v
  under v = move (env v) (λ _ → refl)

  argument : ∀ v → El (reindex δ A) v (start s v)
  argument v = res A (under v) {s} refl x

  private
    strict : ∀ v (Z : Set) (ρ : Names v → Dim Z) →
             let z = world Z (ρ · env v)
                 f : v ⇒ z
                 f = move ρ (λ _ → refl)
             in res (reindex δ A) f (at-source f s) (argument v) ≡ argument z
    strict v Z ρ = trans (comp law (under v) g {s} refl (at-source f s) x)
      (cong₂ (λ p q → res A (move (ρ · env v) p) {s} q x)
             (funext λ j → proof (δ j)) (proof s))
      where
        z = world Z (ρ · env v)
        f : v ⇒ z
        f = move ρ (λ _ → refl)
        g = pull-map δ f
        proof : ∀ t → join-coord (under v) g {t} refl (at-source f t) ≡ refl
        proof (end _) = refl
        proof (var _) = refl

    varying : ∀ v (Z : Set) (ρ : Names v → Dim Z) (σ : Names w → Dim Z)
              (h : ∀ j → act-dim ρ (env v j) ≡ σ j) →
              let z = world Z σ
                  f : v ⇒ z
                  f = move ρ h
              in res (reindex δ A) f (at-source f s) (argument v) ≡ argument z
    varying v Z ρ σ h with Paths.realize (ρ · env v) {g = σ} h
    ... | refl , computes = subst Goal (funext computes) (strict v Z ρ)
      where
        Goal : (∀ j → act-dim ρ (env v j) ≡ (ρ · env v) j) → Set i
        Goal p = let f : v ⇒ world Z (ρ · env v)
                     f = move ρ p
                 in res (reindex δ A) f (at-source f s) (argument v) ≡ argument _

  input : Input (reindex δ A) s
  cap (box input v) = argument v
  wall (box input v) t ()
  attach (box input v) ()
  agree (box input v) t ()
  base-res input {v} {z} f = varying v (Names z) (ren f) (env z) (base f)
  wall-res input f e ()

-- An ordinary reindexing law for the *pure* result family. In Direct
-- the argument values are literally the old values in the new cube.
-- The witnesses that they form a section need not be the same.
module Reindex {X Y i j} {A : Line X i} (B : Family A j) (δ : X → Dim Y) where
  restricted : Family (reindex δ A) j
  Fib restricted w = Fib B (pull δ w)
  push restricted f = push B (pull-map δ f)

  move-value : ∀ w {t u} (e : link (sub δ) w t u) {x y} →
               apply (restriction δ A) w e x ≡ y →
               Fib B (pull δ w) t x → Fib restricted w u y
  move-value w refl refl z = z

  module C = Compare {B = B} {B′ = restricted} (restriction δ A) move-value

  module Graph (a : Section A) where
    Points : Set (lsuc lzero ⊔ i)
    Points = (w : World Y) (t : Coord w) →
             Σ (El (reindex δ A) w t) (val a (pull δ w) t ≡_)

    original : Points
    original w t = val a (pull δ w) t , refl

    values : Points → Values (reindex δ A)
    values g w t = fst (g w t)

    paths : (g : Points) (m : Moves (reindex δ A) (values g)) →
            C.Related a (section (values g) m)
    paths g m w {t} refl = snd (g w t)

    -- Assembly keeps the chosen comparison paths themselves.
    collapse : (R : Rules) (g : Points) → original ≡ g
    collapse R g = funext λ w → funext λ t → single w t (snd (g w t))
      where
        open Derived R using (funext)
        single : ∀ w t {y} (e : val a (pull δ w) t ≡ y) → original w t ≡ (y , e)
        single w t refl = refl

  module Stability (L : ∀ a → Kan (along B a)) (L′ : ∀ a → Kan (along restricted a)) where
    module AtSection (a : Section A) where
      open Graph a
      Law : Points → Set _
      Law g = (m : Moves (reindex δ A) (values g)) →
              Preserves (C.move-result {a} {section (values g) m} (paths g m))
                        (L a) (L′ (section (values g) m))

    Direct : Set _
    Direct = ∀ a → AtSection.Law a (Graph.original a)

    change : (R : Rules) → Direct → ∀ a g → AtSection.Law a g
    change R direct a g = subst (AtSection.Law a) (Graph.collapse a R g) (direct a)
