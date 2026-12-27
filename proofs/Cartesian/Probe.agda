{-# OPTIONS --safe --without-K #-}

-- A Kan input with non-invertible restrictions. A probe sends every
-- name to 0, 1, or one remaining free name. A profile answers each
-- such probe. In particular a line can have equal endpoints and a
-- different value at the free name.
module Cartesian.Probe where

open import Foundation
open import Cartesian.Faces
open import Cartesian.Uniform
open import Cartesian.Filling using (Box)
open import Cartesian.Kripke using (carry; Operation; run; runs)
open import Cartesian.Guarded using (cut) renaming (module Model to Guarded)
open import Cartesian.Reversible using (Reversible; inverse)
open import Cartesian.Dependent using (Fib; push)
open import Cartesian.FunctionExamples using (module Rename)
open import Task.Tree using (Signature; Command)
open import Cartesian.Coherence using (module Functions)
open import Cartesian.Container using (IsSet; pair-set)
open import Cartesian.Bits using (bits-set; bits; bits-kan; label; twice)
open import Cartesian.Context
open import PathRules using (Rules; module Derived)
import Cartesian.Cover
open Box

private
  module Test = Cartesian.Cover ⊤ (λ _ _ → yes refl)

  coord? : (t u : Dim ⊤) → Dec (t ≡ u)
  coord? t (end b) = Test.end? t b
  coord? (end _) (var _) = no λ ()
  coord? (var _) (var _) = yes refl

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

module Model (R : Rules) (X : Set) where
  open Profiles X
  open Derived R using (funext)
  private
    unit-at : ∀ {U : Set} (ρ : U → Dim ⊤) → var · ρ ≡ ρ
    unit-at ρ = funext λ i → id-dim (ρ i)

  active? : ∀ φ (ρ : X → Dim ⊤) → Dec (Active φ ρ)
  active? (surface a) ρ with Test.holds? (act ρ a) var
  ... | yes p = yes (subst (Holds a) (unit-at ρ) (restrict-out a ρ var p))
  ... | no n = no (λ h → n (restrict-in a ρ var (subst (Holds a) (sym (unit-at ρ)) h)))
  active? (diagonal r s) ρ = coord? (act-dim ρ r) (act-dim ρ s)
  active? (both a b) ρ = Test.and? (active? a ρ) (active? b ρ)
  active? (either a b) ρ with active? a ρ | active? b ρ
  ... | yes h | _ = yes (inl h)
  ... | _ | yes h = yes (inr h)
  ... | no m | no n = no λ where
    (inl p) → m p
    (inr p) → n p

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

  module Problem {r φ} (b : Tube A r φ) where
    first : Tube bits r φ
    cap (box first w) = fst (cap (box b w))
    wall (box first w) t p = fst (wall (box b w) t p)
    attach (box first w) p = cong fst (attach (box b w) p)
    agree (box first w) t p q = cong fst (agree (box b w) t p q)
    base-res first f = cong fst (base-res b f)
    wall-res first f e p q = cong fst (wall-res b f e p q)

    -- Check the wall in the probe's own cube. Looking only for a
    -- generic face in w would miss a later diagonal.
    module AtProbe (w : World X) (ρ : Query w) where
      v : World X
      v = world ⊤ (ρ · env w)
      down : w ⇒ v
      down = move ρ (λ _ → refl)

      reply : Coord w → Bool
      reply t with active? φ (env v)
      ... | yes p = snd (wall (box b v) (act-dim ρ t) p) var
      ... | no _ = snd (cap (box b w)) ρ

      here-at : ∀ t p → reply t ≡ snd (wall (box b w) t p) ρ
      here-at t p with active? φ (env v)
      ... | no absent = abort (absent (carry down φ p))
      ... | yes q = trans (sym (cong (λ a → snd a var) (wall-res b down {t} refl p q)))
                           (cong (snd (wall (box b w) t p)) (unit-at ρ))

      start-at : reply (start r w) ≡ snd (cap (box b w)) ρ
      start-at with active? φ (env v)
      ... | no _ = refl
      ... | yes p = trans (cong (λ t → snd (wall (box b v) t p) var) (at-source down r))
          (trans (cong (λ x → snd x var) (attach (box b v) p))
                 (trans (sym (cong (λ x → snd x var) (base-res b down)))
                        (cong (snd (cap (box b w))) (unit-at ρ))))

    module Move {w v : World X} (f : w ⇒ v) (ρ : Query v) where
      module L = AtProbe w (ρ · ren f)
      module N = AtProbe v ρ

      via : ∀ t {u} → act-dim (ren f) t ≡ u → act-dim (ρ · ren f) t ≡ act-dim ρ u
      via t e = trans (sym (act-assoc ρ (ren f) t)) (cong (act-dim ρ) e)

      forth : L.v ⇒ N.v
      ren forth = var
      base forth i = trans (id-dim _) (via (env w i) (base f i))

      reverse : N.v ⇒ L.v
      ren reverse = var
      base reverse i = trans (id-dim _) (sym (via (env w i) (base f i)))

      respect : ∀ {t u} → act-dim (ren f) t ≡ u → L.reply t ≡ N.reply u
      respect {t} e with active? φ (env L.v) | active? φ (env N.v)
      ... | yes p | yes q = cong (λ x → snd x var)
        (wall-res b forth {act-dim (ρ · ren f) t} (trans (id-dim _) (via t e)) p q)
      ... | yes p | no m = abort (m (carry forth φ p))
      ... | no m | yes q = abort (m (carry reverse φ q))
      ... | no _ | no _ = cong (λ x → snd x ρ) (base-res b f)

    result : Filler b
    fill result w t = fill (bits-kan first) w t , λ ρ → AtProbe.reply w ρ t
    same result w = cong₂ _,_ (same (bits-kan first) w) (funext (AtProbe.start-at w))
    on-wall result w t h = cong₂ _,_ (on-wall (bits-kan first) w t h)
      (funext λ ρ → AtProbe.here-at w ρ t h)
    natural result f {t} e = cong₂ _,_ (natural (bits-kan first) f {t} e)
      (funext λ ρ → Move.respect f ρ {t} e)

  kan : Kan A
  kan = Problem.result

  empty : ∀ {r} (b : Tube A r (surface (const false))) w t →
          fill (kan b) w t ≡ travel D (point w (start r w) (cap (box b w))) t
  empty b w t = refl

-- The domain itself admits independently recomputed filling after
-- any substitution. A probe and a change of base commute up to the
-- associativity path of Cartesian dimension substitution.
module Stable (R : Rules) {X Y} (δ : X → Dim Y) where
  module U = Model R X
  module V = Model R Y
  open Profiles X
  open Derived R using (funext)

  private
    restricted : ∀ φ w → Side φ (pull δ w) → Side (restrict δ φ) w
    restricted (surface a) w = restrict-in a δ (env w)
    restricted (diagonal r s) w p = trans (sym (source (sub δ) r w))
      (trans p (source (sub δ) s w))
    restricted (both a b) w (p , q) = restricted a w p , restricted b w q
    restricted (either a b) w (inl p) = inl (restricted a w p)
    restricted (either a b) w (inr p) = inr (restricted b w p)

    module CompareAt {r φ} {b : Tube A r φ} {c}
                     (m : Matches (restriction δ A) b c) (w : World Y) (ρ : Profiles.Query Y w) where
      module L = U.Problem.AtProbe b (pull δ w) ρ
      module N = V.Problem.AtProbe c w ρ
      to-new : L.v ⇒ pull δ N.v
      ren to-new = var
      base to-new x = trans (id-dim _) (act-assoc ρ (env w) (δ x))
      to-old : pull δ N.v ⇒ L.v
      ren to-old = var
      base to-old x = trans (id-dim _) (sym (act-assoc ρ (env w) (δ x)))

      agree-at : ∀ t → L.reply t ≡ N.reply t
      agree-at t with U.active? φ (env L.v) | V.active? (restrict δ φ) (env N.v)
      ... | yes p | yes q = cong (λ z → snd z var)
        (trans (wall-res b to-new {act-dim ρ t} (id-dim _) p h) (walls m N.v refl h q))
        where h = carry to-new φ p
      ... | yes p | no n = abort (n (restricted φ N.v (carry to-new φ p)))
      ... | no n | yes q = abort (n (carry to-old φ (Pull.original {A = A} δ φ N.v q)))
      ... | no _ | no _ = congruent (source (sub δ) r w) _ _ (caps m w)
        where
          congruent : ∀ {t u} (e : t ≡ u) x y →
            apply (restriction δ A) w e x ≡ y → snd x ρ ≡ snd y ρ
          congruent refl x y p = cong (λ z → snd z ρ) p

  uniform : Preserves (restriction δ A) U.kan V.kan
  uniform {end a} m w {t} refl = cong₂ _,_ (cong (label t) (cong (label (end {X = Names w} a)) (cong fst (caps m w))))
    (funext λ ρ → CompareAt.agree-at m w ρ t)
  uniform {var i} m w {t} refl = cong₂ _,_ (cong (label t) (cong (label (start (δ i) w)) (cong fst (caps m w))))
    (funext λ ρ → CompareAt.agree-at m w ρ t)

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

-- New arguments actually appear after restriction. The value type
-- depends on their tag and can be empty. Identify two base names so
-- that a wall which was absent at the generic cube becomes active.
module Moving (R : Rules) (S : Signature) (commands : IsSet (Command S)) where
  module P = Model R Bool
  Value : Bool → Set
  Value false = ⊥
  Value true = Bool

  private
    small : ∀ b → IsSet (Value b)
    small false {()} p q
    small true = bits-set

  no-inverse : ¬ Reversible A
  no-inverse iso′ = no-extension R (fst preimage) (snd preimage)
    where
      preimage = inverse (iso′ weak {end false} refl) loop

  δ : Bool → Dim ⊤
  δ _ = var tt
  φ = diagonal (var false) (var true)
  absent : ¬ Side φ generic
  absent ()
  active : Side (restrict δ φ) generic
  active = refl

  module M = Rename R S commands P.laws P.D name tag Value δ
  module C = M.Sub small
  module T = M.O.G.T

  whole : Kan C.O.functions
  whole = C.Result.I.kan

  -- Compare with an independent fill after substitution and then
  -- read off the newly enabled wall, as an equality of functions.
  on-new-wall : ∀ {r} (b : Tube C.O.functions r φ) t →
    apply C.change generic refl (fill (C.Result.I.kan b) (pull δ generic) t) ≡
    wall (box (C.PullTube.tube r b) generic) t active
  on-new-wall b t = C.PullTube.on-restricted-wall {C.Result.I.kan} {C.Result.J.kan}
    C.uniform b generic t active

  -- An inhabited boundary, even on the empty return fibre. No
  -- terminating program or extraction of a pure result is assumed.
  private
    open Guarded R S commands using (delay)
    open Derived R using (funext)

    spin : ∀ n w t x → T.View n w t x
    spin zero w t x = cut
    spin (suc n) w t x = delay , λ _ → spin n w t x

    shorter : ∀ n w t x → T.drop n (spin (suc n) w t x) ≡ spin n w t x
    shorter zero w t x = refl
    shorter (suc n) w t x = cong (delay ,_) (funext λ _ → shorter n w t x)

    next : ∀ n {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u)
           {x y} (p : res A f e x ≡ y) →
           push (T.stage n) f e p (spin n w t x) ≡ spin n v u y
    next zero f e p = refl
    next (suc n) f {t} e {x} p = cong (delay ,_) (funext λ _ → next n f {t} e {x} p)

    program : Operation T.computation
    T.observe (run program w t x) n = spin n w t x
    T.truncate (run program w t x) n = shorter n w t x
    runs program f {t} e {x} p = T.Equality.ext λ n → next n f {t} e {x} p

  boundary : Tube C.O.functions (end false) φ
  cap (box boundary w) = C.P.abstract-op program w (end false)
  wall (box boundary w) t _ = C.P.abstract-op program w t
  attach (box boundary w) p = refl
  agree (box boundary w) t p q = refl
  base-res boundary f = C.P.restrict-op program f {end false} refl
  wall-res boundary f e p q = C.P.restrict-op program f e

  no-force : ¬ (∀ x → T.Trace wide (end false) x → Fib M.O.B wide (end false) x)
  no-force force = force loop (C.P.call wide (end false)
    (fill (whole boundary) wide (end false)) loop)
