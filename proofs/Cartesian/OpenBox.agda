{-# OPTIONS --safe --without-K #-}

-- One probe of an open term. A wall has its OWN shared value and
-- a specified attachment to the cap. On intersections the attached
-- walls must agree. With judgmental agreement both proofs are refl.
module Cartesian.OpenBox where

open import Foundation
open import Cartesian.Faces using (Dim; end)
open import Cartesian.Decision using (module Test; Decide; decided)
open import Cartesian.Pointed using (Pointed; basepoint)

module Row {V} (eq : Decide V) {i} {Z : Set i} (H : Dim V → Z → Pointed i) where
  open Test eq using (coord?)

  Values : Z → Dim V → Set i
  Values z t = fst (H t z)
  Cell : Dim V → Set i
  Cell t = Σ Z λ z → Values z t
  Side : Set i
  Side = Σ Z λ z → ∀ t → Values z t
  at : ∀ t → Side → Cell t
  at t (z , h) = z , h t

  module AtSource (s : Dim V) (z : Z) (a : Values z s) where
    Wall = Σ Side λ g → at s g ≡ (z , a)
    read : Wall → ∀ t → Values z t
    read (g , p) t = subst (λ x → Values x t) (cong fst p) (snd g t)

    boundary : ∀ h t → (z , read h t) ≡ at t (fst h)
    boundary (g , p) t = sym (shift (λ x → Values x t) (cong fst p) (snd g t))
      where
        shift : ∀ (P : Z → Set i) {x y} (e : x ≡ y) u →
          _≡_ {A = Σ Z P} (x , u) (y , subst P e u)
        shift P refl u = refl

    initial : ∀ h → read h s ≡ a
    initial (g , p) = over p
      where
        over : ∀ {x y : Cell s} (e : x ≡ y) →
          subst (λ q → Values q s) (cong fst e) (snd x) ≡ snd y
        over refl = refl

    record System (P : Set) : Set i where
      field
        side : P → Wall
        agree : ∀ p q → side p ≡ side q
    open System

    -- The test of the side is made at the actual probe. The
    -- origin is recovered even if it only now equals the target.
    solve : ∀ {P} → System P → Dec P → ∀ t → Values z t
    solve b (yes p) t = read (side b p) t
    solve b (no _) t with coord? s t
    ... | yes e = subst (Values z) e a
    ... | no _ = basepoint (H t z)

    same : ∀ {P} (b : System P) h → solve b h s ≡ a
    same b (yes p) = initial (side b p)
    same b (no _) with coord? s s
    ... | yes e = cong (λ q → subst (Values z) q a) (decided coord? e refl)
    ... | no n = abort (n refl)

    applied : ∀ {P} (b : System P) h t p → solve b h t ≡ read (side b p) t
    applied b (yes q) t p = cong (λ w → read w t) (agree b q p)
    applied b (no n) t p = abort (n p)

    free : ∀ {P} (b : System P) h t → ¬ P → ¬ (s ≡ t) → solve b h t ≡ basepoint (H t z)
    free b (yes p) t m n = abort (m p)
    free b (no _) t m n with coord? s t
    ... | yes e = abort (n e)
    ... | no _ = refl

    on-wall : ∀ {P} (b : System P) h t p → (z , solve b h t) ≡ at t (fst (side b p))
    on-wall b h t p = trans (cong (z ,_) (applied b h t p)) (boundary (side b p) t)

    -- Compare independently decided truth values and witnesses.
    stable : ∀ {P Q} (f : Q → P) (g : P → Q) (b : System P) (c : System Q) →
      (∀ q → side b (f q) ≡ side c q) →
      ∀ h k t → solve b h t ≡ solve c k t
    stable f g b c e (yes p) (yes q) t =
      cong (λ w → read w t) (trans (agree b p (f q)) (e q))
    stable f g b c e (yes p) (no n) t = abort (n (g p))
    stable f g b c e (no n) (yes q) t = abort (n (f q))
    stable f g b c e (no n) (no m) t with coord? s t
    ... | yes _ = refl
    ... | no _ = refl

    module Change {P Q} (f : Q → P) (g : P → Q) (b : System P) where
      pulled : System Q
      side pulled = side b ∘ f
      agree pulled p q = agree b (f p) (f q)

  -- Independently specialize the source coordinate as well.
  module Shift {s u} (p : s ≡ u) (z : Z) (a : Values z s)
               {P Q} (f : Q → P) (g : P → Q) (b : AtSource.System s z a P) where
    module Old = AtSource s z a using (solve; module Change)
    module New = AtSource u z (subst (Values z) p a) using (solve; System)
    private
      data-at : ∀ {u} (e : s ≡ u) → AtSource.System u z (subst (Values z) e a) Q
      data-at refl = Old.Change.pulled f g b

    pulled : New.System Q
    pulled = data-at p

    stable : ∀ h k t → Old.solve b h t ≡ New.solve pulled k t
    stable = compare p
      where
        compare : ∀ {u} (e : s ≡ u) h k t → Old.solve b h t ≡
          AtSource.solve u z (subst (Values z) e a) (data-at e) k t
        compare refl = AtSource.stable s z a f g b (data-at refl) (λ q → refl)
