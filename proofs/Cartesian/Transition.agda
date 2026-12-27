{-# OPTIONS --safe --without-K #-}

-- A diagram over a single arrow. The choice of end of that arrow
-- may change under any Cartesian restriction of the ambient context.
module Cartesian.Transition where

open import Foundation
open import Cartesian.Faces using (Dim; var; end; act-dim; bound)
open import Cartesian.Uniform
open import Cartesian.Filling using (Box)
open import Cartesian.Context
open import Cartesian.Dependent using (Family; Fib; push)
open import Cartesian.Reversible using (module LawsOver)
open import PathRules using (Rules)
open Box

private
  variable
    i j : Level
    X Y : Set

infix 5 _≤_
_≤_ : Bool → Bool → Set
false ≤ _ = ⊤
true ≤ false = ⊥
true ≤ true = ⊤

idle : ∀ a → a ≤ a
idle false = tt
idle true = tt

unique : ∀ {a b} (p q : a ≤ b) → p ≡ q
unique {false} _ _ = refl
unique {true} {false} ()
unique {true} {true} _ _ = refl

record Phase (X : Set) : Set₁ where
  field
    state : World X → Bool
    advance : ∀ {w v} → w ⇒ v → state w ≤ state v
open Phase public

change : (X → Dim Y) → Phase X → Phase Y
state (change δ P) w = state P (pull δ w)
advance (change δ P) f = advance P (pull-map δ f)

-- The transition is triggered when the chosen name becomes zero.
at-zero : Phase ⊤
at-zero = record { state = λ w → test (env w tt)
                 ; advance = λ {w} f → grows (ren f) (env w tt) (base f tt) }
  where
    test : ∀ {U} → Dim U → Bool
    test (end false) = true
    test (end true) = false
    test (var _) = false

    grows : ∀ {U V} (σ : U → Dim V) t {u} → act-dim σ t ≡ u → test t ≤ test u
    grows σ (end false) refl = tt
    grows σ (end true) refl = tt
    grows σ (var x) refl with test (σ x)
    ... | false = tt
    ... | true = tt

record Diagram (i : Level) : Set (lsuc i) where
  constructor diagram
  field
    Obj : Bool → Set i
    forward : Obj false → Obj true

  act : ∀ {a b} → a ≤ b → Obj a → Obj b
  act {false} {false} _ = id
  act {false} {true} _ = forward
  act {true} {true} _ = id

  identity : ∀ {a} (p : a ≤ a) x → act p x ≡ x
  identity {false} _ x = refl
  identity {true} _ x = refl

  compose : ∀ {a b c} (p : a ≤ b) (q : b ≤ c) (r : a ≤ c) x →
            act q (act p x) ≡ act r x
  compose {false} {false} {false} _ _ _ x = refl
  compose {false} {false} {true} _ _ _ x = refl
  compose {false} {true} {true} _ _ _ x = refl
  compose {true} {true} {true} _ _ _ x = refl

  line : Phase X → Line X i
  El (line P) w _ = Obj (state P w)
  res (line P) f e = act (advance P f)

  laws : (P : Phase X) → Laws (line P)
  unit (laws P) w t = identity (advance P (keep w))
  comp (laws P) f g e d = compose (advance P f) (advance P g) (advance P (chain f g))

  kan : (P : Phase X) → Kan (line P)
  fill (kan P b) w _ = cap (box b w)
  same (kan P b) _ = refl
  natural (kan P b) f _ = base-res b f
  on-wall (kan P {r} {φ} b) w t h =
    trans (sym (trans (side (start r w)) (attach (box b w) h))) (side t)
    where
      z = var (bound tt)
      base-value = wall (box b (fresh w)) z (extend φ w h)
      side : ∀ u → act (advance P (use {w = w} t)) base-value ≡ wall (box b w) u h
      side u = trans
        (cong (λ e → act e base-value)
          (unique {state P (fresh w)} {state P w}
            (advance P (use {w = w} t)) (advance P (use {w = w} u))))
        (wall-res b (use u) {z} refl (extend φ w h) h)

  uniform : (P : Phase X) (δ : X → Dim Y) →
            Preserves (restriction δ (line P)) (kan P) (kan (change δ P))
  uniform P δ {end _} m w refl = caps m w
  uniform P δ {var _} m w refl = caps m w

  transport : (P : Phase X) → Transport (line P)
  travel (transport P) a _ = arg a
  returns (transport P) a = refl
  across (transport P) f _ = value f
  triangle (transport P) f = right (value f)
    where
      right : ∀ {A : Set i} {x y : A} (p : x ≡ y) → trans p refl ≡ p
      right refl = refl
open Diagram public

record Payload (A : Diagram i) (j : Level) : Set (i ⊔ lsuc j) where
  constructor payload
  field
    Out : (a : Bool) → Obj A a → Set j
    send : ∀ x → Out false x → Out true (forward A x)

  route : ∀ {a b} (s : a ≤ b) {x y} → act A s x ≡ y → Out a x → Out b y
  route {false} {false} _ refl = id
  route {false} {true} _ {x} refl = send x
  route {true} {true} _ refl = id

  family : (P : Phase X) → Family (line A P) j
  Fib (family P) w t = Out (state P w)
  push (family P) f e = route (advance P f)

  private
    initial : ∀ {a} (p : a ≤ a) x v → route p (identity A p x) v ≡ v
    initial {false} _ x v = refl
    initial {true} _ x v = refl

    twice : ∀ {a b c} (s : a ≤ b) (t : b ≤ c) (u : a ≤ c)
            {x y z} (p : act A s x ≡ y) (q : act A t y ≡ z) v →
            route t q (route s p v) ≡
            route u (trans (sym (compose A s t u x)) (trans (cong (act A t) p) q)) v
    twice {false} {false} {false} _ _ _ refl refl v = refl
    twice {false} {false} {true} _ _ _ refl refl v = refl
    twice {false} {true} {true} _ _ _ refl refl v = refl
    twice {true} {true} {true} _ _ _ refl refl v = refl

  displayed : (P : Phase X) → LawsOver.Displayed (laws A P) (family P)
  LawsOver.identity (displayed P) w t = initial (advance P (keep w))
  LawsOver.composition (displayed P) f g e d =
    twice (advance P f) (advance P g) (advance P (chain f g))
open Payload public

-- Fill a dependent pure box before forming the arrow. Even the
-- argument types and the fibres at a fixed world can have higher paths.
module Pure (R : Rules) {X i j} {A : Diagram i} (P : Phase X) (B : Payload A j) where
  D = transport A P
  open Over D
  module C = Compare D D stay

  K : Filling (family B P)
  answer K b a h _ = cap (at-point b a h)
  at-base K b a h = refl
  moves K b f h k e = cap-res b f h k
  at-side K {J} {r} {φ} b a h t p =
    trans (sym (trans (side (start r w)) (attach (at-point b a h) p))) (side t)
    where
      w = cube a
      module W = Fresh R (laws A P) a
      z = var (bound tt)
      h′ = keep-in J W.up h
      p′ = extend φ w p
      v = wall (at-point b W.b h′) z p′
      -- Choose the return proof from the phase edges alone. It must
      -- be the same for all specializations of the fresh coordinate.
      close : (q : state P (fresh w) ≤ state P w) → act A q (arg W.b) ≡ arg a
      close q = trans (compose A (advance P W.weaken) q (idle (state P w)) (arg a))
                      (identity A (idle (state P w)) (arg a))
      f : ∀ u → Step W.b a
      f u = step (use u) (aim (W.down u)) (close (advance P (use u)))
      specialize : state P (fresh w) ≤ state P w → Out B (state P w) (arg a)
      specialize q = route B q (close q) v
      side : ∀ u → specialize (advance P (use {w = w} t)) ≡ wall (at-point b a h) u p
      side u = trans
        (cong specialize
          (unique {state P (fresh w)} {state P w}
            (advance P (use {w = w} t)) (advance P (use {w = w} u))))
        (side-res b (f u) h′ h {z} refl p′ p)

  same-value : C.Action (family B P) (family B P)
  same-value a refl v = v

  stable : C.Preserved same-value K K
  stable m a h refl = C.bottom m a h

module PullPure (R : Rules) {X Y i j} {A : Diagram i} (P : Phase X) (B : Payload A j)
                (δ : X → Dim Y) where
  module U = Pure R P B
  module V = Pure R (change δ P) B
  module L = Pullback R δ U.D
  open Compare U.D L.D′ L.σ
  copy : Action (family B P) (family B (change δ P))
  copy a refl v = v

  consistent : Preserved copy U.K V.K
  consistent {r = end _} m a h refl = bottom m a h
  consistent {r = var _} m a h refl = bottom m a h
