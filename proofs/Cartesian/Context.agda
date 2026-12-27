{-# OPTIONS --safe --without-K #-}

-- The context of a target coordinate and a variable of the target
-- type.  We need just the transport of this variable and its actual
-- comparison paths. Quantifying over arbitrary Section.moves would
-- include the incoherent action in Cubical.Guarded.Decode.
module Cartesian.Context where

open import Foundation
open import Cartesian.Faces hiding (lift)
open import Cartesian.Uniform
open import Cartesian.Dependent using (Family; Fib; push; Boundary; face; lower; sides; module SquareOver)
open import Cartesian.Filling using (Box)
open import Cartesian.Argument using (module Align)
open import Cartesian.Kripke using (Solution; op; run; runs; initial; lateral)
open import PathRules using (Rules; module Derived)
open Box

private
  variable
    X : Set
    i : Level
    A : Line X i

record Point {X i} (A : Line X i) : Set (lsuc lzero ⊔ i) where
  constructor point
  field
    cube : World X
    target : Coord cube
    arg : El A cube target

  DimAt = Coord cube
open Point public

record Step {X i} {A : Line X i} (a b : Point A) : Set i where
  constructor step
  field
    map-w : cube a ⇒ cube b
    aim : act-dim (ren map-w) (target a) ≡ target b
    value : res A map-w aim (arg a) ≡ arg b

  Hits : DimAt a → DimAt b → Set
  Hits t u = act-dim (ren map-w) t ≡ u
open Step public

record Transport {X i} (A : Line X i) : Set (lsuc i) where
  field
    travel : (a : Point A) (t : DimAt a) → El A (cube a) t
    returns : ∀ a → travel a (target a) ≡ arg a
    across : ∀ {a b} (f : Step a b) {t u} (e : Hits f t u) →
             res A (map-w f) e (travel a t) ≡ travel b u
    triangle : ∀ {a b} (f : Step a b) →
               trans (across f (aim f)) (returns b) ≡
               trans (cong (res A (map-w f) (aim f)) (returns a)) (value f)
open Transport public

-- Ordinary uniform coe on the variable suffices. Its chosen values
-- and return paths are unchanged when we align the comparisons.
module FromCoe {X i} {A : Line X i}
               (coe : (a : Point A) (t : DimAt a) → El A (cube a) t)
               (same-at : ∀ a → coe a (target a) ≡ arg a)
               (natural-at : ∀ {a b} (f : Step a b) {t u} (e : Hits f t u) →
                             res A (map-w f) e (coe a t) ≡ coe b u) where
  module Fix {a b} (f : Step a b) = Align {F = El A (cube b)} (target b)
    (λ x → coe (point (cube b) (target b) x))
    (λ x → same-at (point (cube b) (target b) x)) (arg b)
    (natural-at f (aim f))
    (trans (cong (res A (map-w f) (aim f)) (same-at a)) (value f))

  aligned : Transport A
  travel aligned = coe
  returns aligned = same-at
  across aligned f {u = u} e = trans (natural-at f e) (Fix.post f u)
  triangle aligned f = Fix.triangle f

-- Extending the cube by a fresh dimension leaves the parameter
-- unchanged when that dimension is instantiated at any point.
module Fresh (R : Rules) {X i} {A : Line X i} (law : Laws A) (a : Point A) where
  open Derived R using (funext)
  w = cube a
  weaken : w ⇒ fresh w
  ren weaken x = var (free x)
  base weaken x = lifted (env w x)
    where
      lifted : ∀ t → act-dim (λ i → var (free i)) t ≡ embed {⊤} t
      lifted (end _) = refl
      lifted (var _) = refl

  b : Point A
  b = point (fresh w) (act-dim (ren weaken) (target a)) (res A weaken refl (arg a))

  up : Step a b
  up = step weaken refl refl

  down : ∀ t → Step b a
  down t = step (use t) (reduce (target a))
    (trans (comp law weaken (use t) refl (reduce (target a)) (arg a))
      (trans (cong₂ (λ m e → res A (move var m) e (arg a)) (funext same-base) (same-dim (target a)))
             (unit law w (target a) (arg a))))
    where
      reduce : ∀ s → act-dim (ren (use {w = w} t)) (act-dim (ren weaken) s) ≡ s
      reduce (end _) = refl
      reduce (var _) = refl
      same-dim : ∀ s → join-coord weaken (use t) {s} refl (reduce s) ≡ id-dim s
      same-dim (end _) = refl
      same-dim (var _) = refl
      same-base : ∀ x → base (chain weaken (use t)) x ≡ id-dim (env w x)
      same-base x with env w x
      ... | end _ = refl
      ... | var _ = refl

-- A subcontext is closed under further substitution. We use it when
-- inspecting a computation, to select the arguments with a given head.
record Scope {X i} (A : Line X i) : Set (lsuc lzero ⊔ i) where
  field
    In : Point A → Set
    keep-in : ∀ {a b} → Step a b → In a → In b
open Scope public

every : Scope A
In every _ = ⊤
keep-in every _ _ = tt

module Over {X i} {A : Line X i} (D : Transport A) where
  Val : ∀ {j} → Family A j → (a : Point A) → DimAt a → Set j
  Val B a t = Fib B (cube a) t (travel D a t)

  act-on : ∀ {j} (B : Family A j) {a b} (f : Step a b) {t u} →
           Hits f t u → Val B a t → Val B b u
  act-on B f e = push B (map-w f) e (across D f e)

  record Data {j} (B : Family A j) (J : Scope A) (r : Dim X) (φ : Cof X) : Set (lsuc lzero ⊔ i ⊔ j) where
    field
      at-point : ∀ a → In J a → Box (Val B a) (Side φ (cube a)) (start r (cube a))
      cap-res : ∀ {a b} (f : Step a b) h k →
                act-on B f (at-source (map-w f) r) (cap (at-point a h)) ≡ cap (at-point b k)
      side-res : ∀ {a b} (f : Step a b) h k {t u} (e : Hits f t u) p q →
                 act-on B f e (wall (at-point a h) t p) ≡ wall (at-point b k) u q
  open Data public

  record Filling {j} (B : Family A j) : Set (lsuc lzero ⊔ i ⊔ j) where
    field
      answer : ∀ {J r φ} → Data B J r φ → ∀ a → In J a → (t : DimAt a) → Val B a t
      at-base : ∀ {J r φ} (b : Data B J r φ) a h →
                answer b a h (start r (cube a)) ≡ cap (at-point b a h)
      at-side : ∀ {J r φ} (b : Data B J r φ) a h t p →
                answer b a h t ≡ wall (at-point b a h) t p
      moves : ∀ {J r φ} (d : Data B J r φ) {a b} (f : Step a b) h k {t u} (e : Hits f t u) →
              act-on B f e (answer d a h t) ≡ answer d b k u
  open Filling public

  module Solve {j} {B : Family A j} (K : Filling B) {r φ} (b : Boundary B r φ) where
    evaluated : Data B every r φ
    cap (at-point evaluated a h) = cap (face b (cube a)) (travel D a _)
    wall (at-point evaluated a h) t p = wall (face b (cube a)) t p (travel D a t)
    attach (at-point evaluated a h) p = cong (λ g → g (travel D a _)) (attach (face b (cube a)) p)
    agree (at-point evaluated a h) t p q = cong (λ g → g (travel D a t)) (agree (face b (cube a)) t p q)
    cap-res evaluated f h k = lower b (map-w f) (across D f _)
    side-res evaluated f h k e = sides b (map-w f) e (across D f e)

    private
      close : ∀ {w t} {x y : El A w t} (p : x ≡ y) {v} (g : ∀ z → Fib B w t z) →
              v ≡ g x → subst (Fib B w t) p v ≡ g y
      close refl g e = e

    solution : Solution b
    run (op solution) w t x =
      let a = point w t x in subst (Fib B w t) (returns D a) (answer K evaluated a tt t)
    runs (op solution) {w} {v} f {t} {u} e {x} {y} p =
      let a = point w t x
          c = point v u y
          h = step {a = a} {b = c} f e p
      in SquareOver.close (Fib B w t) (Fib B v u) (res A f e) (push B f e)
           (returns D a) (returns D c) (across D h e) p (triangle D h)
           (moves K evaluated h tt tt e)
    initial solution w x =
      let a = point w (start r w) x
      in close (returns D a) (cap (face b w)) (at-base K evaluated a tt)
    lateral solution w t h x =
      let a = point w t x
      in close (returns D a) (wall (face b w) t h) (at-side K evaluated a tt t h)

-- The same comparison handles forgetting a step and changing the
-- ambient cube. A smaller scope can select additional branches.
record Shift {X Y i k} {A : Line X i} {A′ : Line Y k} (d : Index X Y) : Set (lsuc lzero ⊔ i ⊔ k) where
  field
    origin : (a : Point A′) → Coord (back d (cube a))
    argument : (a : Point A′) → El A (back d (cube a)) (origin a)

  input : Point A′ → Point A
  input a = point (back d (cube a)) (origin a) (argument a)
open Shift public

stay : Shift {A = A} {A′ = A} fixed
origin stay = target
argument stay = arg

module Compare {X Y i k} {A : Line X i} {A′ : Line Y k}
               (D : Transport A) (D′ : Transport A′) {d : Index X Y} (σ : Shift {A = A} {A′ = A′} d) where
  module U = Over D
  module V = Over D′

  Action : ∀ {j l} → Family A j → Family A′ l → Set _
  Action B B′ = ∀ a {t u} → link d (cube a) t u → U.Val B (input σ a) t → V.Val B′ a u

  record Match {j l} {B : Family A j} {B′ : Family A′ l}
               (g : Action B B′) {J J′ r φ} (b : U.Data B J r φ)
               (c : V.Data B′ J′ (coord d r) (extent d φ)) : Set (lsuc lzero ⊔ k ⊔ j ⊔ l) where
    field
      include : ∀ a → In J′ a → In J (input σ a)
      bottom : ∀ a h → g a (source d r (cube a)) (cap (U.at-point b (input σ a) (include a h))) ≡
                       cap (V.at-point c a h)
      side : ∀ a h {t u} (e : link d (cube a) t u) p q →
             g a e (wall (U.at-point b (input σ a) (include a h)) t p) ≡ wall (V.at-point c a h) u q
  open Match public

  Preserved : ∀ {j l} {B : Family A j} {B′ : Family A′ l} → Action B B′ →
              U.Filling B → V.Filling B′ → Set _
  Preserved {B = B} {B′} g K L = ∀ {J J′ r φ} {b : U.Data B J r φ}
     {c : V.Data B′ J′ (coord d r) (extent d φ)} (m : Match g b c) a h {t u} (e : link d (cube a) t u) →
     g a e (U.answer K b (input σ a) (include m a h) t) ≡ V.answer L c a h u

identity-action : ∀ {X i j} {A : Line X i} (D : Transport A) (B : Family A j) →
                  Compare.Action D D stay B B
identity-action D B a refl x = x

-- Reindex the very same transport structure. In particular its
-- triangle is retained, not reconstructed from equality of vertices.
module Pullback (R : Rules) {X Y i} {A : Line X i} (δ : X → Dim Y) (D : Transport A) where
  open Derived R using (funext)
  A′ = reindex δ A

  unit-map : ∀ w → base (pull-map δ (keep w)) ≡ base (keep (pull δ w))
  unit-map w = funext λ x → test-at (δ x)
    where
      test-at : ∀ t → at-source (keep w) t ≡ id-dim (start t w)
      test-at (end _) = refl
      test-at (var _) = refl

  comp-map : ∀ {w v z} (f : w ⇒ v) (g : v ⇒ z) →
             base (chain (pull-map δ f) (pull-map δ g)) ≡ base (pull-map δ (chain f g))
  comp-map {w} f g = funext λ x → test-at (δ x)
    where
      test-at : ∀ t → join-coord f g {start t w} (at-source f t) (at-source g t) ≡ at-source (chain f g) t
      test-at (end _) = refl
      test-at (var _) = refl

  laws : Laws A → Laws A′
  unit (laws l) w t x =
    trans (cong (λ b → res A (move var b) (id-dim t) x) (unit-map w))
          (unit l (pull δ w) t x)
  comp (laws l) f g {t} e d x = trans (comp l (pull-map δ f) (pull-map δ g) e d x)
    (cong (λ b → res A (move (ren g · ren f) b) (join-coord f g {t} e d) x) (comp-map f g))

  σ : Shift {A = A} {A′ = A′} (sub δ)
  origin σ = target
  argument σ = arg

  back-step : ∀ {a b} → Step a b → Step (input σ a) (input σ b)
  back-step (step f e p) = step (pull-map δ f) e p

  D′ : Transport A′
  travel D′ a = travel D (input σ a)
  returns D′ a = returns D (input σ a)
  across D′ f = across D (back-step f)
  triangle D′ f = triangle D (back-step f)
