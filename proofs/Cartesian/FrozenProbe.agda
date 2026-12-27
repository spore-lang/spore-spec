{-# OPTIONS --safe --without-K #-}

-- A fresh name and a whole row of probe times present the same
-- higher type. Hence ordinary coe on local VALUES also suffices.
-- It need not arise from independent choices at each probe.
module Cartesian.FrozenProbe where

open import Foundation
open import Cartesian.Faces using (Dim; var; end; bound; free; merge; embed; act-dim; _·_)
open import Cartesian.Uniform
open import Cartesian.Context using (Transport; point; travel)
open import Cartesian.Kripke using (module Category)
open import Cartesian.Higher using (iso; encode; forth)
open import Cartesian.Decision using (Decide)
open import Cartesian.Homogeneous using (module Cube)
open import Cartesian.Presentation using (Equivalent; cells; commuting; at; carries; get; module From)
open import Cartesian.ProbeTypes using (Code; module Model)
open import Cartesian.Axis using (module Display)
open import PathRules using (Rules; module Derived)

module Represent (R : Rules) {U} (eq : Decide U) {X i}
                 (A : Code (Display.Place R eq X) i) where
  open Model R eq using (Env; Query; at-probe; sub-probe; unit-at; module Realize; AnchoredAt)
  open Display R eq using (read; follow; object; Place; Move; Entry; place-set; all-times; module Law; module With)
  open Derived R using (funext)
  open Category R using (module Under)
  open Cube R (object A) using (frozen; axis; module Lawful)
  module Rows = Realize (all-times A) using (object; module AllRows)
  private
    F : fst A → Place X → Set i
    F z a = snd A a z
    S : (w : World X) → Query (fresh w) → Place X
    S w = read (fresh w) (axis w)

    pair : ∀ {w : World X} → Query w → Dim U → Query (fresh w)
    pair ρ s = merge (λ _ → s) ρ

    eta : ∀ {w : World X} (ν : Query (fresh w)) → pair {w} (ν ∘ free) (ν (bound tt)) ≡ ν
    eta ν = funext λ { (bound _) → refl ; (free _) → refl }

    align : ∀ (w : World X) ν → S w ν ≡ (at-probe w (ν ∘ free) , ν (bound tt))
    align w ν = cong (_, ν (bound tt)) (funext λ a → under (env w a))
      where
        under : ∀ d → act-dim ν (embed d) ≡ act-dim (ν ∘ free) d
        under (end _) = refl
        under (var _) = refl

    -- The target of a transport is fixed, including its
    -- coordinate. Only indices, never the values, are sets.
    compare : ∀ w z (g : ∀ ν → F z (S w ν)) {ν μ} → ν ≡ μ →
      ∀ {a b} (p : S w ν ≡ a) (q : a ≡ b) (r : S w μ ≡ b) →
      subst (F z) q (subst (F z) p (g ν)) ≡ subst (F z) r (g μ)
    compare w z g {ν} refl refl q r = cong (λ e → subst (F z) e (g ν)) (place-set q r)

    merge-step : ∀ {w v : World X} (f : w ⇒ v) ρ s →
      pair {v} ρ s · ren (Under.lift-map f) ≡ pair {w} (ρ · ren f) s
    merge-step {w} {v} f ρ s = funext λ { (bound _) → refl ; (free x) → step (ren f x) }
      where
        step : ∀ d → act-dim (pair {v} ρ s) (embed d) ≡ act-dim ρ d
        step (end _) = refl
        step (var _) = refl

    apply-at : ∀ z {α β} (p : α ≡ β) (h : ∀ d → F z (α , d)) t →
      subst (F z) (cong (_, t) p) (h t) ≡ subst (λ γ → ∀ d → F z (γ , d)) p h t
    apply-at z refl h t = refl

  rep : Equivalent frozen Rows.object
  cells rep w t = iso
    (λ (z , g) → z , λ ρ s →
      let ν = pair {w} ρ s in subst (F z) (align w ν) (g ν))
    (λ (z , h) → z , λ ν → subst (F z) (sym (align w ν)) (h (ν ∘ free) (ν (bound tt))))
    (λ (z , g) → cong (z ,_) (funext λ ν →
      compare w z g (eta {w} ν) (align w _) (sym (align w ν)) refl))
    (λ (z , h) → cong (z ,_) (funext λ ρ → funext λ s →
      cancel z (align w (pair {w} ρ s)) (h ρ s)))
    where
      cancel : ∀ z {a b} (p : a ≡ b) x → subst (F z) p (subst (F z) (sym p) x) ≡ x
      cancel z refl x = refl
  commuting rep {w} {v} f e (z , g) = cong (z ,_) (funext λ ρ → funext λ s →
    let ν = pair {v} ρ s
        μ = pair {w} (ρ · ren f) s
        p = follow (Under.lift-map f) {axis w} refl ν
        q = sub-probe f ρ
        r = trans (align w μ) (cong (_, s) q)
    in trans (compare w z g (merge-step f ρ s) p (align v ν) r)
       (trans (sym (compare w z g refl (align w μ) (cong (_, s) q) r))
              (apply-at z q (λ d → subst (F z) (align w (pair {w} (ρ · ren f) d))
                (g (pair {w} (ρ · ren f) d))) s)))

  module Coercion (D : Transport (object A)) = Lawful.Given (Law.laws A) D

  whole : Transport (object A) → AnchoredAt (all-times A) → Kan (object A)
  whole D s = Coercion.whole D (From.transfer rep (Rows.AllRows.whole s))

  -- Align the output with the original shared tag. The path
  -- below comes from coe at the source and may itself be higher.
  open Lawful (Law.laws A) using (select; save; round)
  open Cartesian.ProbeTypes.Model R eq using (Rows)

  Fibre : (w : World X) → Coord w → fst A → Set i
  Fibre w t z = ∀ ρ → F z (read w t ρ)
  slice : ∀ w t z → Rows (all-times A) w z → Fibre w t z
  slice w t z h ρ = h ρ (act-dim ρ t)
  at-source′ : ∀ w t x →
    let y = encode (cells rep w t) x in
    (fst y , slice w t (fst y) (snd y)) ≡ at select w t x
  at-source′ w t (z , g) = cong (z ,_) (funext λ ρ →
    compare w z g (same-probe ρ) (align w (pair {w} ρ (act-dim ρ t))) refl
      (follow (use {w = w} t) {axis w} refl ρ))
    where
      same-probe : ∀ ρ → pair {w} ρ (act-dim ρ t) ≡ ρ · ren (use {w = w} t)
      same-probe ρ = funext λ { (bound _) → refl ; (free _) → refl }

  private
    adjust-tag : ∀ w t (y : El Rows.object w t) (x : El (object A) w t) →
      (fst y , slice w t (fst y) (snd y)) ≡ x →
      Σ (Rows (all-times A) w (fst x)) λ h → slice w t (fst x) h ≡ snd x
    adjust-tag w t y _ refl = snd y , refl

  tube-of : Transport (object A) → ∀ w t z (g : Fibre w t z) →
            Σ (Rows (all-times A) w z) λ h → slice w t z h ≡ g
  tube-of D w t z g =
    let p = Coercion.extension D
        y = at (save p) w t (z , g)
    in adjust-tag w t (encode (cells rep w t) y) (z , g)
         (trans (at-source′ w t y) (round p w t (z , g)))

  step-to : Transport (object A) → Move A
  step-to D α s t n z g = subst (λ γ → F z (γ , t)) (unit-at α)
    (fst (tube-of D (world U α) s z g) var t)

  -- Conversely these local moves determine a natural coercion
  -- on every cube, including comparisons on its source.
  module Steps (go : Move A) where
    module V = With A go using (save; select; round)
    open Lawful (Law.laws A) using (Extension)
    extension : Extension
    at (save extension) w t x = at (get rep) w t (at V.save w t x)
    carries (save extension) {w} {v} f {t} {u} e x =
      trans (carries (get rep) f {t} e (at V.save w t x))
            (cong (at (get rep) v u) (carries V.save f {t} e x))
    round extension w t x = trans (sym (at-source′ w t (at (save extension) w t x)))
      (trans (cong (at V.select w t) (forth (cells rep w t) (at V.save w t x))) (V.round w t x))
    transport : Transport (object A)
    transport = Extension.transport extension

    computes : ∀ w s t x →
      travel transport (point w s x) t ≡ at V.select w t (at V.save w s x)
    computes w s t x = trans (sym (at-source′ w t (at (save extension) w s x)))
      (cong (at V.select w t) (forth (cells rep w s) (at V.save w s x)))
