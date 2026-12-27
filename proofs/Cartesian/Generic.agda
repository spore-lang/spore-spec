{-# OPTIONS --safe --without-K #-}

-- Relative generic arguments. A local argument can first appear after
-- restriction and two old arguments can specialize to the same one.
-- Factor the whole query (substitution AND argument), never the value
-- of the argument alone.
module Cartesian.Generic where

open import Foundation
import Cartesian.Higher as Higher
open import Cartesian.Faces using (act-dim)
open import Cartesian.Uniform
open import Cartesian.Context using (Point; point; cube; target; arg; Step; step; map-w; aim; value)
open import Cartesian.Dependent using (Family; Fib; push)
open import Cartesian.Kripke using (AtDim; at-dim; arrow; hit; one; _∙_; module Category; Product; run; runs)
open import Cartesian.Reversible using (module LawsOver)
open import PathRules using (Rules; module Derived)

private
  variable
    X : Set
    i j k : Level
    A : Line X i

query : ∀ {X i} {A : Line X i} {w : World X} → Coord w → Point A → Set
query {w = w} t z = AtDim {w = w} {cube z} t (target z)

project : ∀ {X i} {A : Line X i} {a b : Point A} → Step a b → query {w = cube a} (target a) b
project f = at-dim (map-w f) (aim f)

module Steps {X i} {A : Line X i} (L : Laws A) where
  identity : (a : Point A) → Step a a
  identity a = step (keep (cube a)) (id-dim (target a)) (unit L _ _ _)

  then-step : ∀ {a b c : Point A} → Step a b → Step b c → Step a c
  then-step {a} f g =
    step (chain (map-w f) (map-w g))
         (join-coord (map-w f) (map-w g) {target a} (aim f) (aim g))
         (LawsOver.combine L (map-w f) (map-w g) {target a} (aim f) (aim g) (value f) (value g))

record Generators {X i} (A : Line X i) (k : Level) : Set (lsuc (i ⊔ k)) where
  field
    IndexAt : (w : World X) → Coord w → Set k
    top : ∀ w t → IndexAt w t → Point A
    leg : ∀ w t u → query {w = w} t (top w t u)

  Visit : (w : World X) → Coord w → Point A → Set (i ⊔ k)
  Visit w t a = Σ (IndexAt w t) λ u → Step (top w t u) a

  reach : ∀ {w t a} → Visit w t a → query {w = w} t a
  reach {w} {t} (u , f) = leg w t u ∙ project f

  field
    locate : ∀ w t a → query {w = w} t a → Visit w t a
    arrives : ∀ w t a f → reach (locate w t a f) ≡ f
    unique : ∀ w t a (z : Visit w t a) → locate w t a (reach z) ≡ z

-- Only the input representation above and the ordinary displayed laws
-- for the output are needed. No Kan assumption enters this proof.
module Represent (R : Rules) {X i j k} {A : Line X i}
                 (L : Laws A) (G : Generators A k)
                 {B : Family A j} (D : LawsOver.Displayed L B) where
  open Generators G
  open Steps L
  open Category R
  open LawsOver L using (composition) renaming (identity to unit-out)
  open Derived R using (funext)

  Result : Point A → Set j
  Result a = Fib B (cube a) (target a) (arg a)

  send : ∀ {a b : Point A} → Step a b → Result a → Result b
  send f = push B (map-w f) (aim f) (value f)

  Code : (w : World X) → Coord w → Set (k ⊔ j)
  Code w t = ∀ u → Result (top w t u)

  read : ∀ {w t} → Code w t → (a : Point A) → Visit w t a → Result a
  read g _ (u , f) = send f (g u)

  eval : ∀ {w t} → Code w t → (a : Point A) → query {w = w} t a → Result a
  eval {w} {t} g a h = read g a (locate w t a h)

  generic-at : ∀ {w t} (g : Code w t) u → eval g (top w t u) (leg w t u) ≡ g u
  generic-at {w} {t} g u =
    trans (cong (read g a) (trans (cong (locate w t a) (sym (right (leg w t u))))
                         (unique w t a (u , identity a))))
          (unit-out D _ _ _ (g u))
    where a = top w t u

  restrict : ∀ {w v : World X} {t u} → AtDim {w = w} {v} t u → Code w t → Code v u
  restrict {v = v} {u = u} f g l = eval g (top v u l) (f ∙ leg v u l)

  after : ∀ {w t} (g : Code w t) (a : Point A) (f : query {w = w} t a)
          {b} (h : Step a b) → send h (eval g a f) ≡ eval g b (f ∙ project h)
  after {w} {t} g a f {b} h = proof (locate w t a f) (arrives w t a f)
    where
      proof : ∀ z → reach z ≡ f → send h (read g a z) ≡ eval g b (f ∙ project h)
      proof (u , r) e = trans
        (composition D (map-w r) (map-w h) {target (top w t u)} (aim r) (aim h) (value r) (value h) (g u))
        (cong (read g b) (trans (sym (unique w t b (u , then-step r h)))
          (cong (locate w t b) (trans (sym (assoc (leg w t u) (project r) (project h)))
                                (cong (_∙ project h) e)))))

  again : ∀ {w v : World X} {t u} (f : AtDim {w = w} {v} t u) (g : Code w t)
          (a : Point A) (p : query {w = v} u a) → eval (restrict f g) a p ≡ eval g a (f ∙ p)
  again {v = v} {u = u} f g a p = proof (locate v u a p) (arrives v u a p)
    where
      proof : ∀ z → reach z ≡ p → read (restrict f g) a z ≡ eval g a (f ∙ p)
      proof (l , h) e = trans (after g _ (f ∙ leg v u l) h)
        (cong (eval g a) (trans (assoc f (leg v u l) (project h)) (cong (f ∙_) e)))

  functions : Line X (k ⊔ j)
  El functions = Code
  res functions f e = restrict (at-dim f e)

  laws : Laws functions
  unit laws w t g = funext λ u → trans (cong (eval g _) (left (leg w t u))) (generic-at g u)
  comp laws f h e d g = funext λ u → trans (again (at-dim f e) g _ (at-dim h d ∙ leg _ _ u))
    (cong (eval g _) (sym (assoc (at-dim f e) (at-dim h d) (leg _ _ u))))

  represent : Product B (k ⊔ j)
  Product.obj represent = functions
  Product.laws represent = laws
  Product.call represent w t g x = eval g (point w t x) (one t)
  Product.commutes represent {w} {v} f {t} {u} e g {x} {y} p =
    trans (after g (point w t x) (one t) (step {b = point v u y} f e p))
      (trans (cong (eval g (point v u y)) (trans (left h) (sym (right h))))
             (sym (again h g (point v u y) (one u))))
    where h = at-dim f e
  Product.abstract-op represent op w t u =
    let a = top w t u in run op (cube a) (target a) (arg a)
  Product.beta represent op {w} {v} f {t} {u} e x =
    trans (again (at-dim f e) (Product.abstract-op represent op w t) a (one u))
          (runs op (map-w h) (aim h) (value h))
    where
      a = point v u x
      h = snd (locate w t a (at-dim f e ∙ one u))
  Product.separate represent {w} {t} {g} {h} p = funext λ u →
    trans (sym (each g u)) (trans (p (arrow (leg w t u)) (hit (leg w t u)) (arg (top w t u))) (each h u))
    where
      each : (code : Code w t) (u : IndexAt w t) →
             eval (restrict (leg w t u) code) (top w t u) (one (target (top w t u))) ≡ code u
      each code u = trans (again (leg w t u) code _ (one _))
        (trans (cong (eval code _) (right (leg w t u))) (generic-at code u))


  -- Fix the composite substitution and its final argument. All
  -- factorizations, including the equality to that composite, form
  -- a contractible type. Map its cells through actual evaluation.
  module Choices {w t} (g : Code w t) a (f : query {w = w} t a) where
    representation : Higher.Iso (Visit w t a) (query {w = w} t a)
    representation = Higher.iso reach (locate w t a) (unique w t a) (arrives w t a)
    module Q = Higher.Fibre representation f
    response : Q.Choices → Result a
    response z = read g a (fst z)
    module Act = Higher.Image response
    compare : ∀ n b → Act.V.Cell n (Act.boundary n b)
    compare n b = Act.cell n b (fst (Q.coherent n b))
