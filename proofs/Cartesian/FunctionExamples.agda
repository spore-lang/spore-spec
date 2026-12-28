{-# OPTIONS --safe --without-K #-}

module Cartesian.FunctionExamples where

open import Foundation
open import Cartesian.Container using (IsSet)
open import Cartesian.Context
open import Cartesian.Dependent using (Family; Fib; push)
open import Cartesian.Exponential using (module Guard; module Substitution)
open import Cartesian.Faces hiding (lift)
open import Cartesian.Filling using (Box)
open import Cartesian.Bits using (bits; lawful; label; twice; bits-set; cancel; bit-tag)
open import Cartesian.Reversible using (Reversible; inverse; contract; module LawsOver)
open import Cartesian.Uniform
open import PathRules using (Rules; module Derived)
open import Task.Tree using (Signature; Command)
open Box

-- Two arbitrary result types. The index is a bit, but its presentation
-- may change with the dimension. No discreteness of the results here.
module Tagged (R : Rules) (S : Signature) (commands : IsSet (Command S))
              {X i j} {A : Line X i} (law : Laws A) (D : Transport A)
              (name : ∀ w t → El A w t → Bool)
              (tag : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u) {x y} →
                     res A f e x ≡ y → name w t x ≡ name v u y)
              (Value : Bool → Set j) where
  B : Family A j
  Fib B w t x = Value (name w t x)
  push B f {t} e {x} p = subst Value (tag f {t} e {x} p)

  open Over D
  module G = Guard R S commands law D B using (module T; unchanged; module Lift)
  module O = LawsOver law using (Displayed; identity; composition; combine; module Guarded)

  displayed : O.Displayed B
  O.identity displayed w t x a = cong (λ p → subst Value p a)
    (bits-set (tag (keep w) {t} (id-dim t) {x} (unit law w t x)) refl)
  O.composition displayed f g {t} {u} e d {x} {y} p q a =
    cancel Value (tag f {t} e {x} p) (tag g {u} d {y} q)
      (tag (chain f g) {t} (join-coord f g {t} e d) {x} (O.combine f g {t} e d p q)) a

  index : ∀ a → DimAt a → Bool
  index a t = name (cube a) t (travel D a t)

  route : ∀ {a b} (f : Step a b) {t u} → Hits f t u → index a t ≡ index b u
  route {a} f {t} e = tag (map-w f) {t} e {travel D a t} (across D f {t} e)

  module LineAt (a : Point A) where
    module W = Fresh R law a using (b; up; down)
    z : DimAt W.b
    z = var (bound tt)
    path : ∀ t → index W.b z ≡ index a t
    path t = route (W.down t) {z} refl
    edge : ∀ t u → index a t ≡ index a u
    edge t u = trans (sym (path t)) (path u)
  open LineAt using (edge)

  K : Filling B
  answer K {r = r} b a h t = subst Value (edge a (start r (cube a)) t) (cap (at-point b a h))
  at-base K {r = r} b a h = cong (λ p → subst Value p (cap (at-point b a h)))
    (bits-set (edge a (start r (cube a)) (start r (cube a))) refl)
  at-side K {J} {r} {φ} b a h t p =
    trans (cong (subst Value (edge a s t)) (sym (trans (at-wall s) (attach (at-point b a h) p))))
      (trans (cancel Value (path s) (edge a s t) (path t) value′) (at-wall t))
    where
      open LineAt a hiding (edge)
      s = start r (cube a)
      h′ = keep-in J W.up h
      p′ = extend φ (cube a) p
      value′ = wall (at-point b W.b h′) z p′
      at-wall : ∀ u → subst Value (path u) value′ ≡ wall (at-point b a h) u p
      at-wall u = side-res b (W.down u) h′ h {z} refl p′ p
  moves K {r = r} d {a} {b} f h k {t} {u} e =
    trans (cancel Value (edge a s t) (route f {t} e) q x)
      (trans (sym (cancel Value p (edge b s′ u) q x))
             (cong (subst Value (edge b s′ u)) (cap-res d f h k)))
    where
      s = start r (cube a)
      s′ = start r (cube b)
      p = route f {s} (at-source (map-w f) r)
      q = trans p (edge b s′ u)
      x = cap (at-point d a h)

  module Same = Compare D D stay using (Preserved; bottom)
  stable : Same.Preserved G.unchanged K K
  stable {r = r} m a h {t} refl = cong (subst Value (edge a (start r (cube a)) t)) (Same.bottom m a h)

  module All = G.Lift K stable using (module Pi)
  module Higher (iso : Reversible A) where
    module P = O.Guarded.ProductAt R S commands displayed iso using (functions; represent)
    kan : Kan P.functions
    kan = All.Pi.kan P.represent

module Rename (R : Rules) (S : Signature) (commands : IsSet (Command S))
              {X Y i j} {A : Line X i} (law : Laws A) (D : Transport A)
              (name : ∀ w t → El A w t → Bool)
              (tag : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u) {x y} →
                     res A f e x ≡ y → name w t x ≡ name v u y)
              (Value : Bool → Set j) (δ : X → Dim Y) where
  module O = Tagged R S commands law D name tag Value using (B; K; stable; module G)
  module M = Substitution R S commands law D O.B δ using (law′; payload; module Stable; module Sδ)
  module P = Pullback R δ D using (D′; σ)
  module N = Tagged R S commands M.law′ P.D′ (λ w → name (pull δ w)) (λ f → tag (pull-map δ f)) Value
    using (K; stable; module Higher)
  open Compare D P.D′ P.σ
  private
    same-transport : ∀ {x y : Bool} {a b : Value x} {p q : x ≡ y} →
                     a ≡ b → subst Value p a ≡ subst Value q b
    same-transport {a = a} {p = p} {q} refl = cong (λ e → subst Value e a) (bits-set p q)

  stable : Preserved M.payload O.K N.K
  stable {r = end _} m a h refl = same-transport (bottom m a h)
  stable {r = var _} m a h refl = same-transport (bottom m a h)

  module Both = M.Stable O.K N.K O.stable N.stable stable using (transfer; module From; module Represented)
  module Sub (small : ∀ b → IsSet (Value b)) = Both.From (λ w t x → small (name w t x))

private
  round : ∀ {U V : Set} (t : Dim U) (u : Dim V) b → label t (label u (label u (label t b))) ≡ b
  round t u b = trans (cong (label t) (twice u (label t b))) (twice t b)

  iso : ∀ {X} → Reversible (bits {X})
  inverse (iso f {t} {u} e) y = label t (label u y) , round u t y
  contract (iso f {t} {u} e) _ (x , refl) =
    pair (sym (round t u x)) _ _
    where
      pair : ∀ {y y′} → y ≡ y′ → (p : label u (label t y) ≡ label u (label t x)) →
             (q : label u (label t y′) ≡ label u (label t x)) →
             (y , p) ≡ (y′ , q)
      pair refl p q = cong (_ ,_) (bits-set p q)

-- Even in a single cube the payload can be a universe. Only the
-- argument has to be presented here by a reversible action.
module Switch (R : Rules) (S : Signature) (commands : IsSet (Command S))
              {X : Set} {j} (Value : Bool → Set j) where
  A : Line X lzero
  A = bits
  tag = bit-tag {X}

  D : Transport A
  travel D a t = label t (label (target a) (arg a))
  returns D a = twice (target a) (arg a)
  across D {a} {b} f {t} {u} e = cong (label u)
    (trans (twice t (label (target a) (arg a))) (tag (map-w f) {target a} (aim f) {arg a} (value f)))
  triangle D f = bits-set _ _

  module T = Tagged R S commands lawful D (λ w t → label t) tag Value using (B; module Higher)
  module H = T.Higher iso
  whole = H.kan

  module Reindex {Y} (δ : X → Dim Y) where
    module M = Rename R S commands lawful D (λ w t → label t) tag Value δ
      using (module N; module M; module Both)
    module New = M.N.Higher iso
    change : Change (sub δ) H.P.functions New.P.functions
    apply change w {t} refl = M.Both.transfer w t

    natural-change : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u)
                     (g : El H.P.functions (pull δ w) t) →
      res New.P.functions f e (apply change w refl g) ≡ apply change v refl (res H.P.functions (pull-map δ f) e g)
    natural-change f {t} {u} e g = Derived.funext R λ y →
      M.M.Sδ.RestrictStep.trace f {t} e {label t (label u y)} {y} (round u t y) refl

    module Result = M.Both.Represented H.P.represent New.P.represent change natural-change (λ w t g x → refl)
      using (uniform; substitute)
    open Result public using (uniform; substitute)
