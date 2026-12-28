{-# OPTIONS --safe --without-K #-}

-- Extra parameters may have arbitrary restriction maps. A section
-- returns all the coherent data, via an equivalence at each query.
module Cartesian.Currying where

open import Foundation
open import Cartesian.Faces using (act-dim)
open import Cartesian.Uniform hiding (back)
open import Cartesian.Context using (Point; point; cube; target; arg)
open import Cartesian.Dependent using (Family; Fib; push)
open import Cartesian.Kripke using (module Maps; AtDim; arrow; hit; _∙_; one; Product)
open import Cartesian.Container using (IsSet; module SetRules; pair-set)
open import Cartesian.Higher using (Iso; iso; encode; decode; back; forth)
open import PathRules using (Rules; module Derived)

module Section (R : Rules) {X i j k} {A : Line X i} (B : Family A j)
               (small : ∀ w t x → IsSet (Fib B w t x))
               (Answer : Point A → Set k)
               (rep : ∀ a → Iso (Fib B (cube a) (target a) (arg a)) (Answer a)) where
  open Derived R using (funext)
  open SetRules R using (pi; prop)
  module M = Maps R B
  module F = M.Represent (M.sets small)
  module P = Product F.represent

  private
    raw-set : ∀ w t → IsSet (M.Raw w t)
    raw-set w t = pi λ v → pi λ u → pi λ _ → pi λ x → small v u x

    function-set : ∀ w t → IsSet (El P.obj w t)
    function-set w t = pair-set (raw-set w t) λ a → prop (M.sets small w t a)

  module With {l} {Z : Line X l} (L : Laws Z) where
    Body = ∀ w t → El Z w t → (x : El A w t) → Answer (point w t x)
    Comp : Body → Set _
    Comp g = ∀ w v (f : w ⇒ v) t u (e : act-dim (ren f) t ≡ u) z x y (p : res A f e x ≡ y) →
             push B f e p (decode (rep (point w t x)) (g w t z x)) ≡
             decode (rep (point v u y)) (g v u (res Z f e z) y)
    Sections = Σ Body Comp

    RawMap = ∀ w t → El Z w t → El P.obj w t
    Nat : RawMap → Set _
    Nat g = ∀ w v (f : w ⇒ v) t u (e : act-dim (ren f) t ≡ u) z →
            res P.obj f e (g w t z) ≡ g v u (res Z f e z)
    Maps = Σ RawMap Nat

    body : Sections → ∀ w t → El Z w t → (x : El A w t) → Fib B w t x
    body g w t z x = decode (rep (point w t x)) (fst g w t z x)

    curry : Sections → Maps
    fst (fst (curry g) w t z) v u f = body g v u (res Z (arrow f) (hit f) z)
    snd (fst (curry g) w t z) v u f a s h x y p =
      trans (snd g v a (arrow h) u s (hit h) (res Z (arrow f) (hit f) z) x y p)
        (cong (λ r → body g a s r y) (comp L (arrow f) (arrow h) (hit f) (hit h) z))
    snd (curry g) w v f t u e z = F.ext {v} {u}
      {res P.obj f e (fst (curry g) w t z)} {fst (curry g) v u (res Z f e z)} λ a s h x →
        cong (λ r → body g a s r x) (sym (comp L f (arrow h) e (hit h) z))

    uncurry : Maps → Sections
    fst (uncurry m) w t z x = encode (rep (point w t x)) (P.call w t (fst m w t z) x)
    snd (uncurry m) w v f t u e z x y p =
      trans (cong (push B f e p) (back (rep (point w t x)) _))
        (trans (P.commutes f e (fst m w t z) p)
          (trans (cong (λ a → P.call v u a y) (snd m w v f t u e z))
                 (sym (back (rep (point v u y)) _))))

    private
      equal : ∀ {d h} {U : Set d} {V : U → Set h} →
              (∀ a (x y : V a) → x ≡ y) → (x y : Σ U V) → fst x ≡ fst y → x ≡ y
      equal uniq (a , p) (.a , q) refl = cong (a ,_) (uniq a p q)

      comp-prop : ∀ a (p q : Comp a) → p ≡ q
      comp-prop a p q = funext λ w → funext λ v → funext λ f → funext λ t → funext λ u →
        funext λ e → funext λ z → funext λ x → funext λ y → funext λ h → small v u y _ _

      nat-prop : ∀ a (p q : Nat a) → p ≡ q
      nat-prop a p q = funext λ w → funext λ v → funext λ f → funext λ t → funext λ u →
        funext λ e → funext λ z → function-set v u _ _

    beta : ∀ g → uncurry (curry g) ≡ g
    beta g = equal comp-prop _ g (funext λ w → funext λ t → funext λ z → funext λ x →
      trans (cong (λ r → encode (rep (point w t x)) (body g w t r x)) (unit L w t z))
            (forth (rep (point w t x)) (fst g w t z x)))

    eta : ∀ m → curry (uncurry m) ≡ m
    eta m = equal nat-prop _ m (funext λ w → funext λ t → funext λ z →
      P.separate {w} {t} {fst (curry (uncurry m)) w t z} {fst m w t z} λ {v} f {u} e x →
        let r = res Z f e z in
        trans (cong (λ b → P.call v u b x) (snd (curry (uncurry m)) w v f t u e z))
          (trans (cong (λ b → body (uncurry m) v u b x) (unit L v u r))
            (trans (back (rep (point v u x)) (P.call v u (fst m v u r) x))
                   (cong (λ b → P.call v u b x) (sym (snd m w v f t u e z))))))

    adjunction : Iso Sections Maps
    adjunction = iso curry uncurry beta eta
