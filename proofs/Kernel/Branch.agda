{-# OPTIONS --safe --without-K --two-level #-}

-- Testing one field specializes *all* fields to its right. Abstract
-- that suffix before eliminating the field. It can itself be an
-- arbitrarily long dependent telescope.
module Kernel.Branch where

open import Syntax hiding (R)
import Foundation as F
import Model as M
import Kernel.Spine as S
import Kernel.Pattern as P

module Tail {g i j k} {Γ : Ctx g} {A : Ty Γ i} {B : Ty (Γ ▻ A) j}
    (C : Ty (Γ ▻ Σ A B) k) where

  result = C [ at-pair A B ]
  motive = Π B result

  -- The substitution can introduce a whole constructor payload, not
  -- just a closed literal. The next domain and the result must move
  -- along the same substitution; the result keeps its new binder.
  module Specialize {d} {Δ : Ctx d} (σ : Sub Δ (Γ ▻ A)) where
    domain = B [ σ ]
    local = result [ lift σ ]
    specialized = motive [ σ ]
    distribute : specialized ≈ Π domain local
    distribute = sub-Π σ

    close : Tm (Δ ▻ domain) local → Tm Δ specialized
    close t = cast (rev distribute) (lam t)

  module At (a : Tm Γ A) where
    open Specialize (single a) public

    module With (b : Tm Γ domain) where
      target = C [ single (pair a b) ]

      restore : local [ single b ] ≈ target
      restore = chain (extend-at (single a) b) (sub-components C a b)

      run : Tm Γ specialized → Tm Γ target
      run f = cast restore (app (cast distribute f) b)

      -- The identical result conversion is used for either choice of
      -- head. This also composes with a nested elimination at the head.
      resume : ∀ {f} → S.Expansion f → S.Expansion (run f)
      resume x = S.convert restore (S.argument (S.convert distribute x) S.fixed)

      reduce : {f : Tm Γ specialized} (t : Tm (Γ ▻ domain) local) →
        f ≃ close t → run f ≃ cast restore (t ⟨ single b ⟩)
      reduce t p = cast-cong restore (then-eq
        (app-cong (then-eq (cast-cong distribute p) (cast-back distribute (lam t))) b)
        (β-app t b))

  -- A neutral subject is never guessed to be a particular constructor.
  -- Its actual two projections are reassembled using dependent eta.
  eliminate : ((x : Tm Γ A) → Tm Γ (motive [ single x ])) →
    (s : Tm Γ (Σ A B)) → Tm Γ (C [ single s ])
  eliminate choose s = cast (inst C (η-pair s)) (At.With.run (fst s) (snd s) (choose (fst s)))

module Boolean {g j k} {Γ : Ctx g} {B : Ty (Γ ▻ Bool) j} (C : Ty (Γ ▻ Σ Bool B) k) where
  open Tail C
  module L = At (bit F.false)
  module R = At (bit F.true)

  module Branches (l : Tm (Γ ▻ L.domain) L.local) (r : Tm (Γ ▻ R.domain) R.local) where
    choose = bool-induction motive (L.close l) (R.close r)
    term = eliminate choose

    false-arm : (b : Tm Γ L.domain) → L.With.run b (choose (bit F.false)) ≃
      cast (L.With.restore b) (l ⟨ single b ⟩)
    false-arm b = L.With.reduce b l (β-false motive (L.close l) (R.close r))

    true-arm : (b : Tm Γ R.domain) → R.With.run b (choose (bit F.true)) ≃
      cast (R.With.restore b) (r ⟨ single b ⟩)
    true-arm b = R.With.reduce b r (β-true motive (L.close l) (R.close r))

    -- The eta wrapper on the whole subject computes, too. Both
    -- equations hold for arbitrary substitutions into the caller.
    on-false : (σ : Sub Δ Γ) (b : Tm Γ L.domain) → ∀ δ →
      let γ = M.substitute σ δ
      in M.sound (term (pair (bit F.false) b) ⟨ σ ⟩) δ F.≡ M.sound l (γ F., M.sound b γ)
    on-false σ b δ = F.refl

    on-true : (σ : Sub Δ Γ) (b : Tm Γ R.domain) → ∀ δ →
      let γ = M.substitute σ δ
      in M.sound (term (pair (bit F.true) b) ⟨ σ ⟩) δ F.≡ M.sound r (γ F., M.sound b γ)
    on-true σ b δ = F.refl

module Choice {g i j k} {Γ : Ctx g} {A : Ty Γ i} {B : Ty Γ j}
    (C : Ty (Γ ▻ Either A B) k)
    (l : Tm (Γ ▻ A) (C [ at-left B ])) (r : Tm (Γ ▻ B) (C [ at-right A ])) where
  term = either-induction C l r

  -- Either payload can have its own dependent field expansion.
  left-arm : (x : Tm Γ A) → S.Expansion (cast (sub-left C x) (l ⟨ single x ⟩))
  left-arm x = S.expands (term (left x)) (β-left C l r x)

  right-arm : (y : Tm Γ B) → S.Expansion (cast (sub-right C y) (r ⟨ single y ⟩))
  right-arm y = S.expands (term (right y)) (β-right C l r y)

  -- In particular C can be a universe. Selection then changes the
  -- expected type of a later branch by ordinary El congruence.
  module After {d} {Δ : Ctx d} (σ : Sub Δ Γ) where
    left-step = λ x → reindex (S.contracts (left-arm x)) σ
    right-step = λ y → reindex (S.contracts (right-arm y)) σ
    left-sound = λ x → M.computation (left-step x)
    right-sound = λ y → M.computation (right-step y)

-- A type-valued match is an ordinary term in U. Selection is the
-- same beta rule as for values, followed by substitution under El.
private
  selected : {t : Tm Γ (U k)} {D : Ty Δ k} (σ : Sub Δ Γ) →
    t ⟨ σ ⟩ ≃ cast (rev (sub-U σ)) (code D) → El t [ σ ] ≈ D
  selected {t = t} {D} σ p = chain (sub-El σ t)
    (chain (El-cong (then-eq (cast-cong (sub-U σ) p) (cast-back (sub-U σ) (code D)))) decode)

module Family {g i j k} {Γ : Ctx g} {A : Ty Γ i} {B : Ty Γ j}
    (L : Ty (Γ ▻ A) k) (R : Ty (Γ ▻ B) k) where
  l = cast (rev (sub-U (at-left {A = A} B))) (code L)
  r = cast (rev (sub-U (at-right {D = B} A))) (code R)
  family = either-body (U k) l r
  motive = El family

  on-left : motive [ at-left B ] ≈ L
  on-left = selected (at-left B) (β-left-open (U k) l r)

  on-right : motive [ at-right A ] ≈ R
  on-right = selected (at-right A) (β-right-open (U k) l r)

  module With (x : Tm (Γ ▻ A) L) (y : Tm (Γ ▻ B) R) where
    open Choice motive (cast (rev on-left) x) (cast (rev on-right) y) public

    on-value : (v : Tm Γ (Either A B)) → Tm Γ (El (cast (sub-U (single v)) (family ⟨ single v ⟩)))
    on-value v = cast (sub-El (single v) family) (term v)

module Condition {g k} {Γ : Ctx g} (F T : Ty Γ k) where
  f = cast (rev (sub-U (single (bit F.false)))) (code F)
  t = cast (rev (sub-U (single (bit F.true)))) (code T)
  family = bool-body (U k) f t
  motive = El family

  on-false : motive [ single (bit F.false) ] ≈ F
  on-false = selected (single (bit F.false)) (β-false (U k) f t)

  on-true : motive [ single (bit F.true) ] ≈ T
  on-true = selected (single (bit F.true)) (β-true (U k) f t)

-- Inspect an arbitrary two-way tag before checking the next field.
-- Each payload can itself be dependent and can occur in the type of
-- the suffix and the result. This is the same Tail rule as for Bool.
module Tagged {g i j l k} {Γ : Ctx g} {X : Ty Γ i} {Y : Ty Γ j}
    {B : Ty (Γ ▻ Either X Y) l} (C : Ty (Γ ▻ Σ (Either X Y) B) k) where
  open Tail C
  module L = Specialize (at-left Y)
  module R = Specialize (at-right X)

  module Branches (l : Tm (Γ ▻ X ▻ L.domain) L.local) (r : Tm (Γ ▻ Y ▻ R.domain) R.local) where
    module Tag = Choice motive (L.close l) (R.close r)
    term = eliminate Tag.term

    left-step : (x : Tm Γ X) (b : Tm Γ (At.domain (left x))) →
      S.Expansion (At.With.run (left x) b (cast (sub-left motive x) (L.close l ⟨ single x ⟩)))
    left-step x b = At.With.resume (left x) b (Tag.left-arm x)

    right-step : (y : Tm Γ Y) (b : Tm Γ (At.domain (right y))) →
      S.Expansion (At.With.run (right y) b (cast (sub-right motive y) (R.close r ⟨ single y ⟩)))
    right-step y b = At.With.resume (right y) b (Tag.right-arm y)

    on-left : (σ : Sub Δ Γ) (x : Tm Γ X) (b : Tm Γ (At.domain (left x))) → ∀ δ →
      let γ = M.substitute σ δ
      in M.sound (term (pair (left x) b) ⟨ σ ⟩) δ F.≡ M.sound l ((γ F., M.sound x γ) F., M.sound b γ)
    on-left σ x b δ = F.refl

    on-right : (σ : Sub Δ Γ) (y : Tm Γ Y) (b : Tm Γ (At.domain (right y))) → ∀ δ →
      let γ = M.substitute σ δ
      in M.sound (term (pair (right y) b) ⟨ σ ⟩) δ F.≡ M.sound r ((γ F., M.sound y γ) F., M.sound b γ)
    on-right σ y b δ = F.refl

-- Both arms use the same C. Each is checked on the *whole* injected
-- constructor and its own telescope, including an empty payload.
module Alternatives {g i j d e k} {Γ : Ctx g} {A : Ty Γ i} {B : Ty Γ j}
    {Δ : Ctx d} {Θ : Ctx e} (xs : P.Fields Γ A Δ) (ys : P.Fields Γ B Θ)
    (C : Ty (Γ ▻ Either A B) k) where
  L = C [ at-left B ]
  R = C [ at-right A ]
  first = P.arrows xs (L [ P.pack xs ])
  second = P.arrows ys (R [ P.pack ys ])

  module Branches (f : Tm Γ first) (g′ : Tm Γ second) where
    module Left = P.Eliminate xs L (P.invoke xs {D = L [ P.pack xs ]} f) same
    module Right = P.Eliminate ys R (P.invoke ys {D = R [ P.pack ys ]} g′) same
    open Choice C Left.body Right.body public

    original-left : ∀ δ →
      M.sound Left.body (M.substitute (P.pack xs) δ) F.≡ M.sound (P.invoke xs {D = L [ P.pack xs ]} f) δ
    original-left = Left.on-fields

    original-right : ∀ δ →
      M.sound Right.body (M.substitute (P.pack ys) δ) F.≡ M.sound (P.invoke ys {D = R [ P.pack ys ]} g′) δ
    original-right = Right.on-fields
