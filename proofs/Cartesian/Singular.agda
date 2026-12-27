{-# OPTIONS --safe --without-K #-}

-- Space-valued probes. An auxiliary coordinate is never a term
-- coordinate of the context or the coordinate being filled.
module Cartesian.Singular where

open import Foundation
open import Cartesian.Faces using (Dim; end; var; _·_; act-dim)
open import Cartesian.Uniform hiding (back)
open import Cartesian.Filling using (Box)
open import Cartesian.Dependent using (Family; Fib; push)
open import Cartesian.Context using (Transport; Shift; module Over; module Compare; stay; identity-action)
open import Cartesian.Coherence using (module Functions)
open import Cartesian.Higher as H using (Iso; iso; paths; encode; module Globe)
open import PathRules using (Rules; module Derived)
open Box

private
  variable
    i j k l : Level
    X Y V W Z : Set
    A : Line X i

-- A change of representation transports every iterated identity
-- type with its two prescribed boundaries, at the same dimension.
module Orders {i j} {T : Set i} {U : Set j} (e : Iso T U) where
  module M = Globe T
  module N = Globe U

  boundary : ∀ n → M.Boundary n → N.Boundary n
  cells : ∀ n b → Iso (M.Cell n b) (N.Cell n (boundary n b))
  boundary zero _ = N.origin
  boundary (suc n) (b , x , y) =
    let f = encode (cells n b) in boundary n b , f x , f y
  cells zero _ = e
  cells (suc n) (b , x , y) = paths (cells n b) x y

module Cubes (R : Rules) {k} (I : Set k) (endpoints : Bool → I)
             (shrink : ∀ p → endpoints false ≡ p) where
  open Derived R using (funext)

  Shape : Set → Set k
  Shape V = V → I

  coord-at : Shape V → Dim V → I
  coord-at p (end b) = endpoints b
  coord-at p (var x) = p x

  specialize : (V → Dim W) → Shape W → Shape V
  specialize σ p = coord-at p ∘ σ

  unchanged : ∀ (p : Shape V) → specialize var p ≡ p
  unchanged p = refl

  substitute : (σ : V → Dim W) (τ : W → Dim Z) (p : Shape Z) →
               specialize σ (specialize τ p) ≡ specialize (τ · σ) p
  substitute σ τ p = funext λ x → lookup (σ x)
    where
      lookup : ∀ d → coord-at (specialize τ p) d ≡ coord-at p (act-dim τ d)
      lookup (end _) = refl
      lookup (var _) = refl

  origin : Shape V
  origin _ = endpoints false

  contract : ∀ (p : Shape V) → origin ≡ p
  contract p = funext λ x → shrink (p x)

  -- The equivalence is for unrestricted cubes. Cubes with prescribed
  -- endpoints can still have nontrivial homotopy.
  represent : (V : Set) (T : Set j) → Iso T (Shape V → T)
  represent V T = iso (λ x _ → x) (λ f → f origin) (λ _ → refl)
                       (λ f → funext λ p → cong f (contract p))

power : Set k → Family A j → Family A (k ⊔ j)
Fib (power P B) w t x = P → Fib B w t x
push (power P B) f e q g p = push B f e q (g p)

module Lift (R : Rules) {X i j k} {A : Line X i} (D : Transport A)
            (P : Set k) (B : Family A j) where
  open Derived R using (funext)
  open Over D

  project : ∀ {J r φ} → Data (power P B) J r φ → P → Data B J r φ
  cap (at-point (project b z) a h) = cap (at-point b a h) z
  wall (at-point (project b z) a h) t p = wall (at-point b a h) t p z
  attach (at-point (project b z) a h) p = cong (λ g → g z) (attach (at-point b a h) p)
  agree (at-point (project b z) a h) t p q = cong (λ g → g z) (agree (at-point b a h) t p q)
  cap-res (project b z) f h l = cong (λ g → g z) (cap-res b f h l)
  side-res (project b z) f h l e p q = cong (λ g → g z) (side-res b f h l e p q)

  fill-power : Filling B → Filling (power P B)
  answer (fill-power K) b a h t z = answer K (project b z) a h t
  at-base (fill-power K) b a h = funext λ z → at-base K (project b z) a h
  at-side (fill-power K) b a h t p = funext λ z → at-side K (project b z) a h t p
  moves (fill-power K) b f h l e = funext λ z → moves K (project b z) f h l e

  constant : ∀ {J r φ} → Data B J r φ → Data (power P B) J r φ
  cap (at-point (constant b) a h) _ = cap (at-point b a h)
  wall (at-point (constant b) a h) t p _ = wall (at-point b a h) t p
  attach (at-point (constant b) a h) p = cong (λ x _ → x) (attach (at-point b a h) p)
  agree (at-point (constant b) a h) t p q = cong (λ x _ → x) (agree (at-point b a h) t p q)
  cap-res (constant b) f h l = cong (λ x _ → x) (cap-res b f h l)
  side-res (constant b) f h l e p q = cong (λ x _ → x) (side-res b f h l e p q)

  reflect : P → Filling (power P B) → Filling B
  answer (reflect z K) b a h t = answer K (constant b) a h t z
  at-base (reflect z K) b a h = cong (λ g → g z) (at-base K (constant b) a h)
  at-side (reflect z K) b a h t p = cong (λ g → g z) (at-side K (constant b) a h t p)
  moves (reflect z K) b f h l e = cong (λ g → g z) (moves K (constant b) f h l e)

-- Simultaneous change of the ambient cube, scope, payload and probe.
-- No equality of the compatibility proofs in two boxes is needed.
module ChangeProbe (R : Rules) {X Y i j k l} {A : Line X i} {A′ : Line Y k}
                   {B : Family A j} {B′ : Family A′ l}
                   (D : Transport A) (D′ : Transport A′) {d : Index X Y}
                   (σ : Shift {A = A} {A′ = A′} d) {g : Compare.Action D D′ σ B B′}
                   {K : Over.Filling D B} {K′ : Over.Filling D′ B′}
                   (stable : Compare.Preserved D D′ σ g K K′) where
  open Derived R using (funext)
  open Compare D D′ σ

  module Source {p} (P : Set p) = Lift R D P B
  module Target {q} (Q : Set q) = Lift R D′ Q B′

  module Both {p q} {P : Set p} {Q : Set q} (ρ : Q → P)
              (α : Action (power P B) (power Q B′))
              (pointwise : ∀ a {t u} (e : link d (Cartesian.Context.cube a) t u) x z →
                           α a e x z ≡ g a e (x (ρ z))) where
    module L = Source P
    module M = Target Q

    preserves : Preserved α (L.fill-power K) (M.fill-power K′)
    preserves {b = b} {c} m a h e = funext λ z →
      trans (pointwise a e _ z) (stable (at z) a h e)
      where
        at : ∀ z → Match g (L.project b (ρ z)) (M.project c z)
        include (at z) = include m
        bottom (at z) v l = trans (sym (pointwise v _ _ z)) (cong (λ f → f z) (bottom m v l))
        side (at z) v l e r s = trans (sym (pointwise v e _ z)) (cong (λ f → f z) (side m v l e r s))

  module Evaluate {p} {P : Set p} (z : P) where
    module L = Source P
    apply-at : Action (power P B) B′
    apply-at a e x = g a e (x z)

    preserves : Preserved apply-at (L.fill-power K) K′
    preserves {b = b} {c} m = stable witness
      where
        witness : Match g (L.project b z) c
        include witness = include m
        bottom witness = bottom m
        side witness = side m

  module Embed {q} (Q : Set q) where
    module M = Target Q
    embed : Action B (power Q B′)
    embed a e x _ = g a e x

    preserves : Preserved embed K (M.fill-power K′)
    preserves {b = b} {c} m a h e = funext λ z → stable (at z) a h e
      where
        at : ∀ z → Match g b (M.project c z)
        include (at z) = include m
        bottom (at z) v l = cong (λ f → f z) (bottom m v l)
        side (at z) v l e r s = cong (λ f → f z) (side m v l e r s)

-- Stability reflects as well, provided the ambient change agrees on
-- constants and on the chosen evaluation points.
module Reflect (R : Rules) {X Y i j k l p q} {A : Line X i} {A′ : Line Y k}
               {B : Family A j} {B′ : Family A′ l} (D : Transport A) (D′ : Transport A′)
               {d : Index X Y} (σ : Shift {A = A} {A′ = A′} d)
               {P : Set p} {Q : Set q} (ρ : Q → P) (z : Q)
               (g : Compare.Action D D′ σ B B′) where
  open Derived R using (funext)
  open Compare D D′ σ
  module L = Lift R D P B
  module M = Lift R D′ Q B′

  lifted : Action (power P B) (power Q B′)
  lifted a e x v = g a e (x (ρ v))

  reflects : {K : U.Filling (power P B)} {H : V.Filling (power Q B′)} →
             Preserved lifted K H → Preserved g (L.reflect (ρ z) K) (M.reflect z H)
  reflects s {b = b} {c} m a h e = cong (λ f → f z) (s witness a h e)
    where
      witness : Match lifted (L.constant b) (M.constant c)
      include witness = include m
      bottom witness v l = funext λ _ → bottom m v l
      side witness v l e r t = funext λ _ → side m v l e r t

module Stable (R : Rules) {X i j k} {A : Line X i}
              (D : Transport A) (P : Set k) (B : Family A j) where
  open Compare D D stay
  open Lift R D P B

  module Given (K : U.Filling B) (s : Preserved (identity-action D B) K K) where
    module Comparison = ChangeProbe R D D stay {g = identity-action D B} {K} {K} s

    stable : Preserved (identity-action D (power P B)) (fill-power K) (fill-power K)
    stable = Comparison.Both.preserves {P = P} {Q = P} id (identity-action D (power P B)) (λ { a refl x z → refl })

    -- Equality of answers, without identifying the boundary proofs.
    recover : ∀ z {J r φ} (b : U.Data B J r φ) a h t →
              U.answer (reflect z (fill-power K)) b a h t ≡ U.answer K b a h t
    recover z b a h t = s m a h {t} refl
      where
        m : Match (identity-action D B) (project (constant b) z) b
        include m _ h = h
        bottom m _ _ = refl
        side m v l {t} refl = agree (U.at-point b v l) t

-- Pointwise equivalences classify all paths in a section of
-- codes. Transport is computed in the decoded section itself.
module CodePaths (R : Rules) {k i j h} (J : Set k) (U : Set j)
                 (read : U → Set i) (E : U → U → Set h)
                 (eq : ∀ X Y → H.Iso (X ≡ Y) (E X Y))
                 (act : ∀ X Y → E X Y → read X → read Y)
                 (computes : ∀ X Y e x → subst read (H.decode (eq X Y) e) x ≡ act X Y e x)
                 where
  open Derived R using (funext)
  module P = Functions R
  Code = J → U
  values : Code → Set (k ⊔ i)
  values T = ∀ p → read (T p)

  Equiv : Code → Code → Set (k ⊔ h)
  Equiv L N = ∀ p → E (L p) (N p)

  module Pair (L N : Code) where
    module Q = P.Paths L
    at-point = λ p → eq (L p) (N p)

    ua : Equiv L N → L ≡ N
    ua e = fst (Q.realize (λ p → H.decode (at-point p) (e p)))

    point : ∀ e p → Q.point (ua e) p ≡ H.decode (at-point p) (e p)
    point e = snd (Q.realize (λ p → H.decode (at-point p) (e p)))

    univalent : H.Iso (L ≡ N) (Equiv L N)
    H.encode univalent q p = H.encode (at-point p) (Q.point q p)
    H.decode univalent = ua
    H.back univalent q = Q.unique _ q λ p →
      trans (point (H.encode univalent q) p) (H.back (at-point p) (Q.point q p))
    H.forth univalent e = funext λ p →
      trans (cong (H.encode (at-point p)) (point e p)) (H.forth (at-point p) (e p))

    compute : ∀ e x → subst values (ua e) x ≡ (λ p → act (L p) (N p) (e p) (x p))
    compute e x = funext λ p → trans (at-value (ua e) p)
      (trans (cong (λ q → subst read q (x p)) (point e p))
             (computes (L p) (N p) (e p) (x p)))
      where
        at-value : ∀ {N : Code} (q : L ≡ N) p →
                   subst values q x p ≡ subst read (Q.point q p) (x p)
        at-value refl p = refl
