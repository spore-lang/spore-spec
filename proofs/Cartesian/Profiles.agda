{-# OPTIONS --safe --without-K #-}

-- The non-surjective probe domain and its components. Keep the
-- argument representation independent of any test for open faces.
module Cartesian.Profiles where

open import Foundation
open import Cartesian.Faces hiding (join)
open import Cartesian.Uniform
open import Cartesian.Coherence using (module Functions)
open import Cartesian.Container using (IsSet; pair-set)
open import Cartesian.Bits using (bits-set; label; twice)
open import Cartesian.Context
open import Cartesian.Components
open import Cartesian.FunctionExamples using (module Tagged)
open import PathRules using (Rules; module Derived)
open import Task.Tree using (Signature; Command)

module Profiles (X : Set) where
  Query : World X → Set
  Query w = Names w → Dim ⊤

  A : Line X lzero
  El A w t = Bool × (Query w → Bool)
  res A f {t} {u} e (b , k) = label u (label t b) , λ ρ → k (ρ · ren f)

  name : ∀ w t → El A w t → Bool
  name w t x = label t (fst x)

  tag : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u) {x y} →
        res A f {t} e x ≡ y → name w t x ≡ name v u y
  tag {v = v} f {t} {u} e {x} p = trans (sym (twice u (label t (fst x)))) (cong (name v u) p)

module Structure (R : Rules) (X : Set) where
  open Profiles X
  open Derived R using (funext)
  set : ∀ w t → IsSet (El A w t)
  set w t = pair-set bits-set (λ _ {a = g} p q → Functions.Paths.unique R g p q (λ _ → bits-set _ _))

  laws : Laws A
  unit laws w t (b , k) = cong (_, k) (twice t b)
  comp laws f g {t} {u} {h} p q (b , k) =
    cong₂ _,_ (cong (label h) (twice u (label t b)))
      (funext λ ρ → cong k (funext λ i → sym (act-assoc ρ (ren g) (ren f i))))

  D : Transport A
  travel D a t = label t (name (cube a) (target a) (arg a)) , snd (arg a)
  returns D a = cong (_, snd (arg a)) (twice (target a) (fst (arg a)))
  across D {a} {b} f {t} {u} e =
    cong₂ _,_ (cong (label u) (trans (twice t (name (cube a) (target a) (arg a)))
      (tag (map-w f) {target a} (aim f) {arg a} (value f)))) (cong snd (value f))
  triangle D {b = b} f = set (cube b) (target b) _ _

open Profiles Bool

-- The weakening map misses a whole input. Both ends of this line
-- agree with the constant input, but the free probe separates them.
root wide : World Bool
root = world ⊥ (λ _ → end false)
wide = world ⊤ (λ _ → end false)

weak : root ⇒ wide
weak = move (λ ()) (λ _ → refl)

private
  middle : Dim ⊤ → Bool
  middle (end _) = false
  middle (var _) = true

loop : El A wide (end false)
loop = false , λ ρ → middle (ρ tt)

loop-ends : ∀ b → snd loop (λ _ → end b) ≡ false
loop-ends _ = refl

no-extension : (R : Rules) (x : El A root (end false)) → ¬ (res A weak {end false} refl x ≡ loop)
no-extension R x eq = absurd (trans (sym (cong (λ z → snd z (λ _ → end false)) eq))
  (trans (cong (snd x) (Derived.funext R λ ())) (cong (λ z → snd z var) eq)))
  where
    absurd : false ≡ true → ⊥
    absurd ()

module Connected (R : Rules) (X : Set) where
  module P = Profiles X
  open Derived R using (funext)

  at-root : World X → Bool → Point P.A
  at-root w k = point w (end false) (k , λ _ → false)

  -- One fresh coordinate selects a profile, the other is the
  -- target of the original argument. At 0 we see a constant input,
  -- at 1 we see the given argument, including its whole profile.
  module Bridge (a : Point P.A) where
    w = cube a
    v = fresh (fresh w)
    k = P.name w (target a) (arg a)
    choose : Dim ⊤ → Bool → Bool
    choose (end false) _ = false
    choose _ b = b

    answer : P.Query v → Bool
    answer ρ = choose (ρ (bound tt)) (snd (arg a) (λ i → ρ (free (free i))))
    z : Point P.A
    z = point v (var (free (bound tt))) (k , answer)

    down : ∀ b t → v ⇒ w
    down b t = chain (use {w = fresh w} (end b)) (use {w = w} t)

    left : Step z (at-root w k)
    left = step (down false (end false)) refl refl

    right : Step z a
    right = step (down true (target a)) refl (cong (_, snd (arg a)) (twice (target a) (fst (arg a))))

    route : Walk (at-root generic k) a
    route = join (edge (step {a = at-root generic k} {at-root w k} (to w) refl refl))
                 (join (reverse (edge left)) (edge right))

  classify : Classes P.A Bool
  discrete classify = bits-set
  index classify a = P.name (cube a) (target a) (arg a)
  along classify {a} f = P.tag (map-w f) {target a} (aim f) {arg a} (value f)
  sample classify w t k = label t k , λ _ → false
  names classify w t k = twice t k
  connected classify a b p = join (reverse (Bridge.route a))
    (subst (λ k → Walk (at-root generic k) b) (sym p) (Bridge.route b))

-- The same Program as for ordinary outputs can now be filled at
-- arbitrary higher outputs. The implementation is the original
-- moving-argument construction, with the new function representation.
module Higher (R : Rules) (S : Signature) (commands : IsSet (Command S))
              {j} (Value : Bool → Set j) where
  module H = Responses R S commands Value

  module Instance (X : Set) where
    module D = Structure R X
    module P = Profiles X
    module B = Tagged R S commands D.laws D.D P.name P.tag Value using (B; module All)
    module Rep = H.Present (Connected.classify R X) using (represent)
    module Fill = B.All.Pi Rep.represent using (kan)

    whole : Kan (H.functions {X})
    whole = Fill.kan

  module Reindex {X Y} (δ : X → Dim Y) = H.Reindex δ (Instance.whole X) (Instance.whole Y)
