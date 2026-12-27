{-# OPTIONS --safe --without-K #-}

-- A sufficient condition on open arguments, independent of the
-- payload's truncation level. Restriction may add or identify inputs.
module Cartesian.Components where

open import Foundation
open import Cartesian.Faces using (Dim; var; bound; end)
open import Cartesian.Uniform
open import Cartesian.Context using (Point; point; cube; target; arg; Step; step; map-w; aim; value)
open import Cartesian.Container using (IsSet)
open import Cartesian.Dependent using (Family; Fib; push)
open import Cartesian.Kripke using (Product; Operation; run; runs)
open import Cartesian.RuntimeArrow using (module Runtime; module TraceLaws)
open import PathRules using (Rules; module Derived)
open import Task.Tree using (Signature; Command)
open import Cartesian.Filling using (Box)
open Box

data Walk {X i} {A : Line X i} : Point A → Point A → Set (lsuc lzero ⊔ i) where
  edge : ∀ {a b} → Step a b → Walk a b
  reverse : ∀ {a b} → Walk a b → Walk b a
  join : ∀ {a b c} → Walk a b → Walk b c → Walk a c

record Classes {X i l} (A : Line X i) (I : Set l) : Set (lsuc lzero ⊔ i ⊔ l) where
  field
    discrete : IsSet I
    index : Point A → I
    along : ∀ {a b} → Step a b → index a ≡ index b
    -- Every label is visible locally. A particular argument need
    -- not extend to a larger cube.
    sample : ∀ w t → I → El A w t
    names : ∀ w t k → index (point w t (sample w t k)) ≡ k
    connected : ∀ a b → index a ≡ index b → Walk a b
open Classes public

-- Use a single runtime of representatives over I. The representation
-- does not depend on the set of ambient dimension names.
module Responses (R : Rules) (S : Signature) (commands : IsSet (Command S))
                 {l j} {I : Set l} (Value : I → Set j) where
  labels : Line ⊤ l
  El labels _ _ = I
  res labels f e = id
  outputs : Family labels j
  Fib outputs _ _ = Value
  push outputs f e = subst Value
  module V = Runtime R S commands outputs

  Response : I → Set j
  Response = V.Trace generic (end false)
  Code = ∀ k → Response k

  functions : ∀ {X} → Line X (l ⊔ j)
  El functions _ _ = Code
  res functions f e = id

  module Present {X i} {A : Line X i} (C : Classes A I) where
    open Classes C renaming (index to idx; along to label; discrete to unique; sample to rep;
                             names to covers; connected to connect)
    open Derived R using (funext)

    family : Family A j
    Fib family w t x = Value (idx (point w t x))
    push family {w} {v} f {t} {u} e {x} {y} p =
      subst Value (label (step {a = point w t x} {point v u y} f e p))
    module U = Runtime R S commands family
    module F = TraceLaws R S commands family outputs
    module G = TraceLaws R S commands outputs family

    Local : Point A → Set j
    Local a = U.Trace (cube a) (target a) (arg a)

    encode : ∀ a → Local a → Response (idx a)
    encode (point w t x) = F.M.lift {w} {t} {x} {generic} {end false} {idx (point w t x)} id
    decode : ∀ a → Response (idx a) → Local a
    decode (point w t x) = G.M.lift {generic} {end false} {idx (point w t x)} {w} {t} {x} id

    local-round : ∀ a z → decode a (encode a z) ≡ z
    local-round a = F.Round.exact {cube a} {target a} {arg a} {generic} {end false} {idx a}
                                  id id (λ _ → refl)
    code-round : ∀ a z → encode a (decode a z) ≡ z
    code-round a = G.Round.exact {generic} {end false} {idx a} {cube a} {target a} {arg a}
                                 id id (λ _ → refl)

    restrict : ∀ {a b} (f : Step a b) z →
      subst Response (label f) (encode a z) ≡
      encode b (push U.computation (map-w f) (aim f) (value f) z)
    restrict {a} {b} f z =
      trans (carry (idx b) (label f))
        (F.Pre.exact {cube a} {cube b} {generic} (map-w f) {target a} (aim f) {arg a}
          (value f) {end false} {idx b} id z)
      where
        carry : ∀ k (p : idx a ≡ k) → subst Response p (encode a z) ≡
          F.M.lift {cube a} {target a} {arg a} {generic} {end false} {k} (subst Value p) z
        carry _ refl = refl

    private
      injective : ∀ a {u v} → encode a u ≡ encode a v → u ≡ v
      injective a {u} {v} p =
        trans (sym (local-round a u)) (trans (cong (decode a) p) (local-round a v))

      read : Code → ∀ a → Local a
      read g a = decode a (g (idx a))

      moves : ∀ {a b} (f : Step a b) g →
        push U.computation (map-w f) (aim f) (value f) (read g a) ≡ read g b
      moves {a} {b} f g = injective b
        (trans (sym (restrict f (read g a)))
         (trans (cong (subst Response (label f)) (code-round a (g (idx a))))
          (trans (dependent (label f)) (sym (code-round b (g (idx b)))))))
        where
          dependent : ∀ {u v} (p : u ≡ v) → subst Response p (g u) ≡ g v
          dependent refl = refl

      module Abstract (o : Operation U.computation) where
        result : ∀ a → Response (idx a)
        result a = encode a (run o (cube a) (target a) (arg a))

        path : ∀ {a b} → Walk a b → idx a ≡ idx b
        path (edge f) = label f
        path (reverse w) = sym (path w)
        path (join u v) = trans (path u) (path v)

        -- Transport along the zigzag in the result family only.
        -- There is no inverse operation on input restrictions.
        follows : ∀ {a b} → Walk a b → (p : idx a ≡ idx b) →
                  subst Response p (result a) ≡ result b
        follows {a} {b} (edge f) p = trans
          (cong (λ q → subst Response q (result a)) (unique p (label f)))
          (trans (restrict f _) (cong (encode b) (runs o (map-w f) (aim f) (value f))))
        follows {a} {b} (reverse w) p = flip p (follows w (sym p))
          where
            flip : ∀ {u v} {x : Response u} {y : Response v} (q : u ≡ v) →
                   subst Response (sym q) y ≡ x → subst Response q x ≡ y
            flip refl = sym
        follows {a} {b} (join {b = m} w k) p = compose (path w) (path k) p
          (follows w (path w)) (follows k (path k))
          where
            compose : ∀ {u v z} {x : Response u} {y : Response v} {r : Response z}
                      (s : u ≡ v) (t : v ≡ z) (d : u ≡ z) →
                      subst Response s x ≡ y → subst Response t y ≡ r → subst Response d x ≡ r
            compose refl refl d e h =
              trans (cong (λ p → subst Response p _) (unique d refl)) (trans e h)

        origin : I → Point A
        origin k = point generic (end false) (rep generic (end false) k)
        code : Code
        code k = subst Response (covers generic (end false) k) (result (origin k))
        computes : ∀ a → read code a ≡ run o (cube a) (target a) (arg a)
        computes a = trans (cong (decode a) (follows (connect (origin k) a p) p)) (local-round a _)
          where
            k = idx a
            p = covers generic (end false) k

    represent : Product U.computation (l ⊔ j)
    Product.obj represent = functions
    unit (Product.laws represent) _ _ _ = refl
    comp (Product.laws represent) _ _ _ _ _ = refl
    Product.call represent w t g x = read g (point w t x)
    Product.commutes represent {w} {v} f {t} {u} e g {x} {y} p =
      moves (step {a = point w t x} {point v u y} f e p) g
    Product.abstract-op represent o w t = Abstract.code o
    Product.beta represent o {v = v} f {u = u} e x = Abstract.computes o (point v u x)
    Product.separate represent {w} {t} {a} {b} e = funext λ k →
      subst (λ r → a r ≡ b r) (covers w t k) (equal (rep w t k))
      where
        equal : ∀ x → a (idx (point w t x)) ≡ b (idx (point w t x))
        equal x = let u = point w t x in
          trans (sym (code-round u _))
            (trans (cong (encode u) (e (keep w) (id-dim t) x)) (code-round u _))

  -- Every filler of a constant code line agrees with its cap. Thus
  -- this applies to independently constructed Kan structures, including
  -- the output of Exponential.Guard.Lift, and preserves whole codes.
  constant : ∀ {X} (K : Kan (functions {X})) {r φ} (b : Tube functions r φ) w t →
             fill (K b) w t ≡ cap (box b w)
  constant K {r} b w t = trans (sym (at-coord t)) (trans (at-coord (start r w)) (same (K b) w))
    where
      z = var (bound tt)
      at-coord : ∀ s → fill (K b) (fresh w) z ≡ fill (K b) w s
      at-coord s = natural (K b) (use s) {z} refl

  uniform : ∀ {X Y} (δ : X → Dim Y) (K : Kan (functions {X})) (L : Kan (functions {Y})) →
            Preserves (restriction δ functions) K L
  uniform δ K L {end _} {b = b} {c} m w {t} refl =
    trans (constant K b (pull δ w) t) (trans (caps m w) (sym (constant L c w t)))
  uniform δ K L {var _} {b = b} {c} m w {t} refl =
    trans (constant K b (pull δ w) t) (trans (caps m w) (sym (constant L c w t)))

  module Reindex {X Y} (δ : X → Dim Y) (K : Kan (functions {X})) (L : Kan (functions {Y})) where
    stable = uniform δ K L
    module Q = Pull {A = functions} δ

    substitute : ∀ {r φ} (b : Tube functions r φ) w t →
                 fill (K b) (pull δ w) t ≡ fill (L (Q.tube b)) w t
    substitute b w t = stable (Q.matches b) w {t} refl
