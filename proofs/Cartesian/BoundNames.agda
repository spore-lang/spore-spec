{-# OPTIONS --safe --without-K #-}

-- Recover the pure transport test from arbitrary choices of raw
-- fillers. No compatibility of the supplied choices is assumed.
module Cartesian.BoundNames where

open import Foundation
open import Cartesian.Faces using (Dim; end; var; _+ᵈ_; bound; embed; _·_; merge; act-dim)
open import Cartesian.Uniform hiding (fixed)
open import Cartesian.Kripke using (AtDim; at-dim; arrow; hit; _∙_; module Category)
open import Cartesian.Decision using (Decide)
open import Cartesian.ProbeTypes using (Code; module Model)
open import Cartesian.ProbeFamily using (at-code)
open import Cartesian.ProbeLines using (module Probe)
open import Cartesian.ProbeTest using (module Test)
open import Cartesian.Observed using (module AtProbe)
open import Cartesian.Axis using (module Display)
open import Cartesian.BindAxis using (module Bind)
open import Cartesian.Higher using (iso)
open import Cartesian.Presentation using (Equivalent; cells; commuting; module From)
open import PathRules using (Rules; module Derived)

module Generic (R : Rules) {X i} {A : Line X i} (law : Laws A) where
  -- A value at the generic world supplies every cap entry.
  at-start : ∀ s (w : World X) → AtDim {w = generic} {w} s (start s w)
  at-start s w = at-dim (to w) refl

  link-cap : ∀ r {w v : World X} (f : w ⇒ v) →
    at-start r w ∙ at-dim f (at-source f r) ≡ at-start r v
  link-cap (end b) f = Category.along-cap R (end b) f
  link-cap (var x) f = Category.along-cap R (var x) f

  module Given (K : Kan A) (s : Dim X) (x : El A generic s) where
    open Operations K using (vacant; empty-tube)
    base-at : ∀ w → El A w (start s w)
    base-at w = res A (to w) {s} refl x
    stable : ∀ {w v} (f : w ⇒ v) → res A f (at-source f s) (base-at w) ≡ base-at v
    stable {w} f = trans (comp law (to w) f {s} refl (at-source f s) x)
      (cong (λ h → res A (arrow h) {s} (hit h) x) (link-cap s f))

    input : Tube A s vacant
    input = empty-tube base-at stable
    answer : Filler input
    answer = K input

module Family (R : Rules) {U} (eq : Decide U) {X i} (A : Code (Model.Env R eq X) i) where
  open Model R eq using (Env; pull-code; env-set; sub-probe; module Realize)
  open Probe R eq using (Travel; plug)
  open Bind R eq using (eval; module Along)
  open Display R eq using (Place; object; follow; module Law)
  open Derived R using (funext)
  open AtProbe R eq A using (Covered)

  All : Set (lsuc i)
  All = ∀ {V} (δ : X → Dim (⊤ +ᵈ V)) → Kan (object (at-code (eval δ) A))

  module Fixed {Y} (δ : X → Dim Y) where
    old : X → Dim (⊤ +ᵈ Y)
    old x = embed (δ x)
    L = pull-code δ A
    L′ = at-code {X = Place Y} fst L

    index : at-code (eval old) A ≡ L′
    index = cong (λ p → at-code p A) (funext λ a → funext λ x → same-at a (δ x))
      where
        same-at : ∀ (a : Place Y) d →
          act-dim (merge (λ (_ : ⊤) → snd a) (fst a)) (embed d) ≡ act-dim (fst a) d
        same-at a (end _) = refl
        same-at a (var _) = refl

    rep : Equivalent (Realize.object L) (object L′)
    cells rep w t = iso id id (λ _ → refl) (λ _ → refl)
    commuting rep f {t} e (z , g) = cong (z ,_) (funext λ ρ →
      agree z (sub-probe f ρ) (follow f {t} e ρ) (g (ρ · ren f)))
      where
        agree : ∀ z {a b : Place Y} (p : fst a ≡ fst b) (q : a ≡ b) h →
          subst (λ α → snd L α z) p h ≡ subst (λ a → snd L′ a z) q h
        agree z p refl h = cong (λ e → subst (λ α → snd L α z) e h) (env-set p refl)

  fixed : All → Test.Raw R eq A
  fixed all δ = From.transfer (Fixed.rep δ)
    (subst (λ C → Kan (object C)) (Fixed.index δ) (all (Fixed.old δ)))

  -- The varying input may have a higher tag. Compare that tag
  -- along specialization of the fresh coordinate to the cap.
  travel : Covered → All → Travel A
  travel cover all l s t z a = subst (snd A (plug t · l)) tag (snd y (plug t))
    where
      L = at-code (eval l) A
      h = fst (cover (plug s · l) z a)
      u = Along.collect l A (var , s) z h
      module Given = Generic.Given R (Law.laws L) (all l) s (z , u) using (answer)
      d = Given.answer
      w : World U
      w = generic
      axis : Coord (fresh w)
      axis = var (bound tt)
      y = fill d (fresh w) axis
      tag : fst y ≡ z
      tag = cong fst (trans (natural d (use {w = w} (start s w)) {axis} refl) (same d w))
