{-# OPTIONS --safe --without-K #-}

-- Necessity of the joint-pair condition for an arbitrary family,
-- given filling after adding two independent dimensions. Keep ALL
-- the readings of the old names in each of the four corners.
module Cartesian.ProbeTest where

open import Foundation
open import Cartesian.Faces using (Dim; var; end; _+ᵈ_; bound; free; embed; lift; merge;
                                  act-dim; _·_; act-assoc; restrict)
open import Cartesian.Uniform
open import Cartesian.Filling using (Box)
import Cartesian.Kripke
open import Cartesian.Decision using (Decide)
open import Cartesian.Anchored using (Separates)
open import Cartesian.FourEdges using (module Probe)
open import Cartesian.ProbeTypes using (Code; module Model)
open import PathRules using (Rules; module Derived)
open Box

module Test (R : Rules) {U} (eq : Decide U) where
  open Derived R using (funext)
  open Probe U using (tables; necessary)
  open Model R eq using (Env; Query; env-set; sub-probe; pull-code; module Realize; module Reindex;
                         composite; AnchoredAt; localizes)

  module Extend {Y i} (A : Code (Env Y) i) where
    Z = fst A
    V : Z → Set i
    V z = ∀ β → snd A β z

    -- π keeps the test square, ι keeps the old names.
    ι : Y → Dim (Y +ᵈ Bool)
    ι = var ∘ bound
    π : Bool → Dim (Y +ᵈ Bool)
    π = var ∘ free

    module New = Realize (pull-code ι A) using (object; row; module Fibre)
    L = New.object
    T = tables V

    private
      evaluate : Change (sub π) T L
      apply evaluate w _ (z , g) = z , λ ρ → g ρ ((ρ · env w) ∘ bound)

      natural-eval : ∀ {w v} (f : w ⇒ v) {t u} (p : act-dim (ren f) t ≡ u)
        (x : El T (pull π w) t) →
        res L f {t} p (apply evaluate w {t} refl x) ≡ apply evaluate v {u} refl (res T (pull-map π f) {t} p x)
      natural-eval {w} {v} f p (z , g) = cong (z ,_) (funext λ ρ → run (g (ρ · ren f)) (sub-probe f ρ))
        where
          run : ∀ {α β} (h : V z) (e : α ≡ β) →
                subst (New.row z) e (h (α ∘ bound)) ≡ h (β ∘ bound)
          run h refl = refl

      module Input = ChangeTube π evaluate natural-eval

      spread : World Bool → World (Y +ᵈ Bool)
      spread w = world (Y +ᵈ Names w) (lift (env w))

      inc : ∀ w → w ⇒ pull π (spread w)
      inc w = move (var ∘ free) (λ x → go (env w x))
        where
          go : ∀ t → act-dim (var ∘ free) t ≡ embed {Y} {Names w} t
          go (var _) = refl
          go (end _) = refl

      wide : ∀ {M N : Set} (f : M → Dim N) t →
             act-dim (lift f) (embed {Y} t) ≡ embed (act-dim f t)
      wide f (var _) = refl
      wide f (end _) = refl

      widen : ∀ {w v : World Bool} → w ⇒ v → spread w ⇒ spread v
      widen {w} f = move (lift (ren f)) λ where
        (bound _) → refl
        (free x) → trans (wide (ren f) (env w x)) (cong embed (base f x))

      collect : ∀ w t → El L (spread w) (embed t) → El T w t
      collect w t (z , g) = z , λ ρ β → g (merge β ρ)

      correct : ∀ z {α β} (p : α ≡ β) x (q : (α ∘ bound) ≡ (β ∘ bound)) →
        subst (New.row z) p x ≡ subst (λ a → snd A a z) q x
      correct z refl x q = cong (λ e → subst (λ a → snd A a z) e x) (env-set refl q)

      paired : ∀ {M N : Set} (f : M → Dim N) (β : Env Y) (ρ : Env N) →
               merge β ρ · lift f ≡ merge β (ρ · f)
      paired f β ρ = funext (λ { (bound _) → refl ; (free x) → take (f x) })
        where
          take : ∀ d → act-dim (merge β ρ) (embed d) ≡ act-dim ρ d
          take (end _) = refl
          take (var _) = refl

      collects : ∀ {w v : World Bool} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u)
        (x : El L (spread w) (embed t)) →
        res T f {t} e (collect w t x) ≡
        collect v u (res L (widen f) {embed t} (trans (wide (ren f) t) (cong embed e)) x)
      collects {w} f e (z , g) = cong (z ,_) (funext λ ρ → funext λ β →
        sym (trans (correct z (sub-probe (widen f) (merge β ρ)) (g (merge β ρ · lift (ren f))) refl)
                   (adjust (paired (ren f) β ρ) refl)))
        where
          adjust : ∀ {σ τ : Query (spread w)} → σ ≡ τ → ∀ q →
            subst (λ a → snd A a z) q (g σ) ≡ g τ
          adjust refl q = cong (λ e → subst (λ a → snd A a z) e _) (env-set q refl)

      enter : ∀ {M : Set} (t : Dim M) → act-dim (var ∘ free) t ≡ embed {Y} t
      enter (end _) = refl
      enter (var _) = refl

      start-wide : ∀ r w → embed (start r w) ≡ start (act-dim π r) (spread w)
      start-wide (end _) w = refl
      start-wide (var _) w = refl

      module Return {r φ} (b : Tube T r φ) (d : Filler (Input.tube r b)) where
        from : ∀ w t → El T w t
        from w t = collect w t (fill d (spread w) (embed t))

        initial : ∀ w → from w (start r w) ≡ cap (box b w)
        initial w = trans (cong (collect w (start r w) ∘ fill d (spread w)) (start-wide r w))
          (trans (cong (collect w (start r w)) (same d (spread w)))
            (cong (collect w (start r w) ∘ apply evaluate (spread w) (source (sub π) r (spread w)))
              (sym (base-res b (inc w)))))

        boundary : ∀ w t h → from w t ≡ wall (box b w) t h
        boundary w t h = trans (cong (collect w t) (on-wall d (spread w) (embed t) q))
          (cong (collect w t ∘ apply evaluate (spread w) {embed t} refl)
            (sym (wall-res b (inc w) {t} (enter t) h (Pull.original {A = T} π φ (spread w) q))))
          where
            q = restrict-side π φ (spread w) (Cartesian.Kripke.carry (inc w) φ h)

        solution : Filler b
        fill solution = from
        same solution = initial
        on-wall solution = boundary
        natural solution {w} {v} f {t} {u} e = trans (collects f {t} e (fill d (spread w) (embed t)))
          (cong (collect v u) (natural d (widen f) {embed t} (trans (wide (ren f) t) (cong embed e))))

    transfer : Kan L → Kan T
    transfer K {r} b = Return.solution b (K (Input.tube r b))

    separates : Kan L → Separates V V
    separates K = necessary R V (transfer K)

  -- Existence after every substitution, without a comparison
  -- between the supplied choices.
  Raw : ∀ {X i} → Code (Env X) i → Set (lsuc i)
  Raw {X} A = ∀ {Y} (δ : X → Dim Y) → Kan (Realize.object (pull-code δ A))

  module Criterion {X i} (A : Code (Env X) i) where
    -- Two fresh names after each substitution suffice. No
    -- decision procedure for equality of the old names is used.
    necessary-all : Raw A → AnchoredAt A
    necessary-all K w = E.separates
      (subst (λ B → Kan (Realize.object B)) (sym (composite (env w) E.ι A)) (K (E.ι · env w)))
      where
        module E = Extend (pull-code (env w) A) using (ι; separates)

    module Build (s : AnchoredAt A) where
      whole : Kan (Realize.object A)
      whole = Realize.AllRows.whole A s

      all : Raw A
      all δ = Realize.AllRows.whole (pull-code δ A) (localizes δ A s)

      stable : ∀ {Y} (δ : X → Dim Y) → Preserves (Reindex.conversion δ A) whole (all δ)
      stable δ = Reindex.AllRows.stable δ A s

    -- Reconstruct a uniform choice from arbitrary local ones.
    module Uniformize (K : Raw A) = Build (necessary-all K)
