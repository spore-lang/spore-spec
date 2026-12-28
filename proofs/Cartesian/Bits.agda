{-# OPTIONS --safe --without-K #-}

-- Shared changing presentation of a bit for the guarded examples.
module Cartesian.Bits where

open import Foundation
open import Cartesian.Faces
open import Cartesian.Uniform
open import Cartesian.Container using (IsSet)
open import Cartesian.Decision using (decided; bool?)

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

private
  action : AxisTransport (bits {X})
  AxisTransport.slide action w s t b = label t (label s b)
  AxisTransport.stays action w s = twice s
  AxisTransport.specializes action w s t b = cong (label t) (twice s b)
  AxisTransport.square action f {s} {t} {u} {d} p q b =
    cong (label d) (trans (twice t _) (sym (twice u _)))

bits-kan : Kan {X = X} bits
bits-kan = AxisTransport.whole action

bits-set : IsSet Bool
bits-set = decided bool?

cancel : ∀ {i} (C : Bool → Set i) {x y z} (e : x ≡ y) (p : y ≡ z) (q : x ≡ z)
         (v : C x) → subst C p (subst C e v) ≡ subst C q v
cancel C refl p q v = cong (λ h → subst C h v) (bits-set p q)

bit-tag : ∀ {w v : World X} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u)
      {x y} → res bits f {t} e x ≡ y → label t x ≡ label u y
bit-tag f {t} {u} e {x} p = trans (sym (twice u (label t x))) (cong (label u) p)
