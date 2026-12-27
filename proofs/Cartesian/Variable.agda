{-# OPTIONS --safe --without-K #-}

-- A concrete freely adjoined parameter. It can be identified with
-- another coordinate, fixed, or introduced after an application.
-- This tests the context extension lemma, not Kan for the interval.
module Cartesian.Variable where

open import Foundation
open import Cartesian.Faces using (Dim; var; end; act-dim; act-assoc; bound; free; merge; embed; _+ᵈ_)
open import Cartesian.Uniform hiding (coord; back)
open import Cartesian.Coherence using (module Functions)
open import Cartesian.Context using (Point; point; cube; target; arg; Transport; travel; returns; across;
                                    triangle; Step; step; map-w; aim; value)
open import Cartesian.Generic
open import Cartesian.Kripke using (AtDim; at-dim; arrow; hit; _∙_)
open import PathRules using (Rules; module Derived)

module Input (X : Set) where
  A : Line X lzero
  El A w _ = Coord w
  res A f e = act-dim (ren f)
  laws : Laws A
  unit laws w t = id-dim
  comp laws f g e d = act-assoc (ren g) (ren f)

  D : Transport A
  travel D a t = arg a
  returns D a = refl
  across D f _ = value f
  triangle D f = right (value f)
    where
      right : ∀ {U : Set} {x y : U} (p : x ≡ y) → trans p refl ≡ p
      right refl = refl

  module Free (R : Rules) (w : World X) where
    open Derived R using (funext)
    up : Names w → Coord (fresh w)
    up i = var (free i)
    weak : ∀ r → act-dim up r ≡ embed r
    weak (end _) = refl
    weak (var _) = refl
    include : w ⇒ fresh w
    include = move up (λ i → weak (env w i))

    top : Coord w → Point A
    top t = point (fresh w) (act-dim up t) (var (bound tt))
    leg : ∀ t → query {w = w} t (top t)
    leg t = at-dim include refl

    module Target (v : World X) where
      σ : Coord v → (Names w → Coord v) → Names (fresh w) → Coord v
      σ a = merge (λ _ → a)
      side : ∀ a (ρ : Names w → Coord v) r {s} → act-dim ρ r ≡ s → act-dim (σ a ρ) (embed r) ≡ s
      side a ρ (end _) p = p
      side a ρ (var _) p = p
      coord : ∀ a (ρ : Names w → Coord v) r {s} → act-dim ρ r ≡ s → act-dim (σ a ρ) (act-dim up r) ≡ s
      coord a ρ (end _) p = p
      coord a ρ (var _) p = p

      extend-by : ∀ t {u} a → AtDim {w = w} {v} t u → Step (top t) (point v u a)
      extend-by t a (at-dim (move ρ b) e) =
        step (move (σ a ρ) (λ i → side a ρ (env w i) (b i))) (coord a ρ t e) refl

      forget : ∀ t {u a} → Step (top t) (point v u a) → AtDim {w = w} {v} t u
      forget t z = leg t ∙ project z

      back : ∀ a (ρ : Names w → Coord v) r {s} (p : act-dim ρ r ≡ s) →
        trans (sym (act-assoc (σ a ρ) up r)) (trans (cong (act-dim (σ a ρ)) (weak r)) (side a ρ r p)) ≡ p
      back a ρ (end _) p = refl
      back a ρ (var _) p = refl

      beta : ∀ t {u} a (f : AtDim {w = w} {v} t u) → forget t (extend-by t a f) ≡ f
      beta (end z) a (at-dim (move ρ b) e) =
        cong (λ g → at-dim (move ρ g) e) (funext λ i → back a ρ (env w i) (b i))
      beta (var z) a (at-dim (move ρ b) e) =
        cong (λ g → at-dim (move ρ g) e) (funext λ i → back a ρ (env w i) (b i))

      local : ∀ a (ρ : Names w → Coord v) r {s} (p : act-dim (σ a ρ) (embed r) ≡ s) →
        side a ρ r (trans (sym (act-assoc (σ a ρ) up r)) (trans (cong (act-dim (σ a ρ)) (weak r)) p)) ≡ p
      local a ρ (end _) p = refl
      local a ρ (var _) p = refl

      eta : ∀ t {u a} (h : Step (top t) (point v u a)) → extend-by t a (forget t h) ≡ h
      eta t {u} {a} (step (move ρ b) e p) = subst Good canonical split b e a p
        where
          Good : (Names (fresh w) → Coord v) → Set
          Good ψ = ∀ b e a (p : ψ (bound tt) ≡ a) →
            let h : Step (top t) (point v u a)
                h = step (move ψ b) e p
            in extend-by t a (forget t h) ≡ h
          canonical : σ a (ρ ∘ free) ≡ ρ
          canonical = funext λ where
            (bound tt) → sym p
            (free _) → refl
          split : Good (σ a (ρ ∘ free))
          split b e .a refl = cong₂ (λ m d → step (move (σ a (ρ ∘ free)) m) d refl)
            (funext λ i → local a (ρ ∘ free) (env w i) (b i)) (again t e)
            where
              again : ∀ r {s} (q : act-dim (σ a (ρ ∘ free)) (act-dim up r) ≡ s) →
                coord a (ρ ∘ free) r (trans (sym (act-assoc (σ a (ρ ∘ free)) up r)) q) ≡ q
              again (end _) q = refl
              again (var _) q = refl

  generators : Rules → Generators A lzero
  Generators.IndexAt (generators R) _ _ = ⊤
  Generators.top (generators R) w t _ = Free.top R w t
  Generators.leg (generators R) w t _ = Free.leg R w t
  Generators.locate (generators R) w t (point v u a) f = tt , Free.Target.extend-by R w v t a f
  Generators.arrives (generators R) w t (point v u a) f = Free.Target.beta R w v t a f
  Generators.unique (generators R) w t (point v u a) (tt , z) = cong (tt ,_) (Free.Target.eta R w v t z)

-- The same example has both kinds of irreversible substitution. The
-- new parameter can be kept free and can subsequently collide with 0.
module Changes where
  open Input ⊥
  small : World ⊥
  small = world ⊥ (λ ())
  large = fresh small
  add : small ⇒ large
  add = move (λ ()) (λ ())
  reset : large ⇒ small
  reset = use (end false)
  z : Coord large
  z = var (bound tt)
  missing : ∀ x → ¬ (res A add {end false} refl x ≡ z)
  missing (end _) ()
  missing (var ())
  distinct : ¬ (z ≡ end false)
  distinct ()
  collision : res A reset {end false} refl z ≡ res A reset {end false} refl (end false)
  collision = refl
