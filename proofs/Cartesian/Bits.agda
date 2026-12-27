{-# OPTIONS --safe --without-K #-}

-- Shared changing presentation of a bit for the guarded examples.
module Cartesian.Bits where

open import Foundation
open import Cartesian.Faces
open import Cartesian.Filling using (Box)
open import Cartesian.Uniform
open import Cartesian.Container using (IsSet)
open Box

private
  variable
    X : Set

label : Dim X → Bool → Bool
label (end true) true = false
label (end true) false = true
label (end false) b = b
label (var _) b = b

twice : (t : Dim X) (b : Bool) → label t (label t b) ≡ b
twice (end true) false = refl
twice (end true) true = refl
twice (end false) b = refl
twice (var _) b = refl

bits : Line X lzero
El bits _ _ = Bool
res bits f {t} {u} e b = label u (label t b)

lawful : Laws {X = X} bits
unit lawful w t b = twice t b
comp lawful f g {t} {u} {h} p q b = cong (label h) (twice u (label t b))

-- Compare every section to the value at the fresh coordinate.
bits-kan : Kan {X = X} bits
fill (bits-kan {r = r} b) w t = label t (label (start r w) (cap (box b w)))
same (bits-kan {r = r} b) w = twice (start r w) _
on-wall (bits-kan {r = r} {φ = φ} b) w t h =
  trans (cong (label t) (trans (cong (label (start r w))
    (sym (trans (side (start r w)) (attach (box b w) h)))) (twice (start r w) _))) (side t)
  where
    z = var (bound tt)
    side : ∀ s → label s (wall (box b (fresh w)) z (extend φ w h)) ≡ wall (box b w) s h
    side s = wall-res b (use s) {z} refl (extend φ w h) h
natural (bits-kan {r = r} b) {w} {v} f {t} {u} e =
  cong (label u) (trans (twice t _) (trans (sym (twice (start r v) _))
                                        (cong (label (start r v)) (base-res b f))))

private
  normalize : ∀ {a b : Bool} → a ≡ b → a ≡ b
  normalize {false} {false} p = refl
  normalize {true} {true} p = refl

  recover : ∀ {a b : Bool} (p : a ≡ b) → normalize p ≡ p
  recover {false} refl = refl
  recover {true} refl = refl

bits-set : IsSet Bool
bits-set {false} {false} p q = trans (sym (recover p)) (recover q)
bits-set {true} {true} p q = trans (sym (recover p)) (recover q)

cancel : ∀ {i} (C : Bool → Set i) {x y z} (e : x ≡ y) (p : y ≡ z) (q : x ≡ z)
         (v : C x) → subst C p (subst C e v) ≡ subst C q v
cancel C refl p q v = cong (λ h → subst C h v) (bits-set p q)

bit-tag : ∀ {w v : World X} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u)
      {x y} → res bits f {t} e x ≡ y → label t x ≡ label u y
bit-tag f {t} {u} e {x} p = trans (sym (twice u (label t x))) (cong (label u) p)
