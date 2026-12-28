{-# OPTIONS --safe --without-K #-}

-- Re-abstract any old name (or several identified names) as
-- the filling coordinate, leaving the others as parameters.
module Cartesian.BindAxis where

open import Foundation
open import Cartesian.Uniform
open import Cartesian.Faces using (Dim; end; var; _+ᵈ_; bound; free; lift; embed; _·_; merge;
                                  act-dim; act-assoc; surface; const)
open import Cartesian.Filling using (Box)
open import Cartesian.Decision using (Decide)
open import Cartesian.Anchored using (Joint)
open import Cartesian.ProbeTypes using (Code; from-set; module Model)
open import Cartesian.ProbeFamily using (at-code)
open import Cartesian.ProbeTest using (module Test)
open import Cartesian.Observed using (module AtProbe)
open import Cartesian.Context using (Transport)
open import Cartesian.FrozenProbe using (module Represent)
open import Cartesian.Axis using (module Display)
open import Cartesian.Container using (module SetRules)
open import PathRules using (Rules; module Derived)
open Box

private
  variable
    X Y : Set
    i : Level

module Bind (R : Rules) {U} (eq : Decide U) where
  open Model R eq using (Env; Query; Rows; AnchoredAt; unit-at; env-set)
  open Display R eq using (Place; all-times; Move; object; module With; Entry; post; unit-place; module Readings)
  open Derived R using (funext)

  eval : (X → Dim (⊤ +ᵈ Y)) → Place Y → Env X
  eval δ (α , t) = merge (λ _ → t) α · δ

  module Along {X Y i} (δ : X → Dim (⊤ +ᵈ Y)) (A : Code (Env X) i) where
    line = at-code (eval δ) A
    -- A row indexed by all times is one ordinary row over
    -- the enlarged set of names. Its old tag is unchanged.
    module Read (w : World Y) where
      old : World X
      old = world (⊤ +ᵈ Names w) (lift (env w) · δ)
      V = Rows (all-times line) w
      W = Rows A old

      private
        here-at : ∀ (ν : Query old) →
          eval δ (((ν ∘ free) · env w) , ν (bound tt)) ≡ ν · env old
        here-at ν = funext λ x → trans (cong (λ h → act-dim h (δ x)) same-map)
                                           (sym (act-assoc ν (lift (env w)) (δ x)))
          where
            under : ∀ d → act-dim (ν ∘ free) d ≡ act-dim ν (embed d)
            under (end _) = refl
            under (var _) = refl
            same-map : merge (λ _ → ν (bound tt)) ((ν ∘ free) · env w) ≡ ν · lift (env w)
            same-map = funext λ where
              (bound _) → refl
              (free x) → under (env w x)

      save : ∀ z → V z → W z
      save z g ν = subst (λ α → snd A α z) (here-at ν) (g (ν ∘ free) (ν (bound tt)))
      read : ∀ z → W z → V z
      read z g ρ t = let ν = merge (λ (_ : ⊤) → t) ρ
                      in subst (λ α → snd A α z) (sym (here-at ν)) (g ν)
      round : ∀ z g → read z (save z g) ≡ g
      round z g = funext λ ρ → funext λ t → cancel (here-at (merge (λ _ → t) ρ)) (g ρ t)
        where
          cancel : ∀ {α β} (p : α ≡ β) (x : snd A α z) →
            subst (λ a → snd A a z) (sym p) (subst (λ a → snd A a z) p x) ≡ x
          cancel refl x = refl

    inherited : AnchoredAt A → AnchoredAt (all-times line)
    inherited s w z u x y e = trans (sym (round z x)) (trans (cong (read z)
      (s old z (save z u) (save z x) (save z y)
        (cong (λ d → fst d , save (fst d) (fst (snd d)) , save (fst d) (snd (snd d))) e))) (round z y))
      where open Read w

    -- Even an operation that depends on the whole cube suffices.
    with-coe : Transport (object line) → Test.Raw R eq A → Kan (object line)
    with-coe D K = Represent.whole R eq line D (inherited (Test.Criterion.necessary-all R eq A K))

    module Build (fixed : Test.Raw R eq A) (go : Move line) where
      L = line
      module LineOp = Display.With R eq L go using (whole; module Problem)
      test = inherited (Test.Criterion.necessary-all R eq A fixed)
      whole : Kan (object L)
      whole = LineOp.whole test
      coe : Transport (object L)
      coe = Represent.Steps.transport R eq L go

      module Reindex {V} (σ : Y → Dim V) where
        module G = Display.Across R eq σ L go using (conversion; module Uniform; module Tubes)
        open G public using (conversion; module Tubes)
        open G.Uniform test public using (stable; substitute; new-wall)

    -- Representing a reading before or after binding the name
    -- chooses the same old probe, up to equality of indices.
    private
      commute : ∀ (a : Place Y) β → β · eval δ a ≡ eval δ (post β a)
      commute (α , t) β = funext λ x →
        trans (act-assoc β (merge (λ _ → t) α) (δ x)) (cong (λ h → act-dim h (δ x)) calc)
        where
          calc : β · merge (λ (_ : ⊤) → t) α ≡ merge (λ _ → act-dim β t) (β · α)
          calc = funext λ { (bound _) → refl ; (free _) → refl }

    collect : ∀ a x → AtProbe.Table R eq A (eval δ a) x → Entry line x a
    collect a x g β = subst (λ γ → snd A γ x) (commute a β) (g β)

    reads : ∀ a x g → Readings.extract line a x (collect a x g) ≡
                         AtProbe.read R eq A (eval δ a) x g
    reads a x g = compare (commute a var) (unit-place a) (unit-at (eval δ a)) (g var)
        where
          compare : ∀ {α b c} (p : α ≡ eval δ b) (q : b ≡ c) (r : α ≡ eval δ c) h →
            subst (λ d → snd line d x) q (subst (λ γ → snd A γ x) p h) ≡
            subst (λ γ → snd A γ x) r h
          compare p refl r h = cong (λ e → subst (λ γ → snd A γ x) e h) (env-set p r)

-- A code and all its name substitutions can have ordinary
-- filling while coercion in the original name is impossible.
module Lost (R : Rules) where
  eq : Decide ⊤
  eq _ _ = yes refl
  open Model R eq using (Env; AnchoredAt; pointwise; module Classifier)
  open Display R eq using (object)
  hold : Dim ⊤ → Set
  hold (end true) = ⊥
  hold _ = ⊤

  code : Code (Env ⊤) lzero
  code = ⊤ , λ α _ → hold (α tt)

  module Classified = Classifier.Global lzero code using (section; moves; input; aligned)

  anchored : AnchoredAt code
  anchored = pointwise code (from-set code (SetRules.prop R (λ _ _ → refl)))

  module Fixed = Test.Criterion.Build R eq code anchored using (whole; all; stable)

  name : ⊤ → Dim (⊤ +ᵈ ⊥)
  name _ = var (bound tt)

  module Bound = Bind.Along R eq name code using (line; inherited; with-coe)
  L = object Bound.line

  box₀ : Tube L (end false) (surface (const false))
  cap (box box₀ w) = tt , λ _ → tt
  wall (box box₀ w) t ()
  attach (box box₀ w) ()
  agree (box box₀ w) t ()
  base-res box₀ f = cong (tt ,_) (Derived.funext R (λ _ → refl))
  wall-res box₀ f e ()

  impossible : ¬ Kan L
  impossible K = snd (fill (K box₀) generic (end true)) (λ ())

  no-coe : ¬ Transport L
  no-coe D = impossible (Bound.with-coe D Fixed.all)
