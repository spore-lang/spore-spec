{-# OPTIONS --safe --without-K #-}

-- One answer for every probe into a cube of fixed arity U. The
-- answer type can see the entire probed environment. Different
-- probes may have arbitrarily high spaces of answers.
module Cartesian.ProbeSpace where

open import Foundation
open import Cartesian.Faces using (Dim; end; var; Cof; Active; _·_; act-dim; act-assoc; restrict;
                                  surface; diagonal; both; either; restrict-in)
open import Cartesian.Uniform
open import Cartesian.Filling using (Box)
open import Cartesian.Anchored using (same-line)
open import Cartesian.Kripke using (carry)
open import Cartesian.Container using (IsSet; module SetRules)
open import Cartesian.Decision using (Decide; decided; module Test)
open import PathRules using (Rules; module Derived)
open Box

private
  variable
    X Y : Set
    i j : Level

module Probes (R : Rules) {U : Set} (eq : Decide U) where
  open Derived R using (funext)
  open Test eq

  Env : Set → Set
  Env X = X → Dim U

  Query : World X → Set
  Query w = Env (Names w)

  env-set : IsSet (Env X)
  env-set = SetRules.pi R λ _ → decided coord?

  at-probe : (w : World X) → Query w → Env X
  at-probe w ρ = ρ · env w

  sub-probe : ∀ {w v : World X} (f : w ⇒ v) (ρ : Query v) →
              at-probe w (ρ · ren f) ≡ at-probe v ρ
  sub-probe {w = w} f ρ = funext λ i →
    trans (sym (act-assoc ρ (ren f) (env w i))) (cong (act-dim ρ) (base f i))

  unit-at : (ρ : Env X) → var · ρ ≡ ρ
  unit-at ρ = funext λ i → id-dim (ρ i)

  -- One cell at the probe itself determines its reading at any
  -- larger cube. The correction below uses only discreteness of
  -- the probe indices, never of the elements of F.
  module Family {X i} (F : Env X → Set i) where
    Table : World X → Set i
    Table w = ∀ ρ → F (at-probe w ρ)

    restrict-to : ∀ {w v} → w ⇒ v → Table w → Table v
    restrict-to f g ρ = subst F (sub-probe f ρ) (g (ρ · ren f))

    line : Line X i
    El line w _ = Table w
    res line f _ = restrict-to f

    private
      merge : ∀ {a b c} (p : a ≡ b) (q : b ≡ c) (r : a ≡ c) x →
              subst F q (subst F p x) ≡ subst F r x
      merge refl q r x = cong (λ e → subst F e x) (env-set q r)

      adjust : ∀ w (g : Table w) {ρ σ} → ρ ≡ σ → ∀ p →
               subst F p (g ρ) ≡ g σ
      adjust w g {ρ} refl p = cong (λ e → subst F e (g ρ)) (env-set p refl)

    laws : Laws line
    unit laws w t g = funext λ ρ → adjust w g refl _
    comp laws {w} f h e l g = funext λ ρ →
      let q = funext (λ i → sym (act-assoc ρ (ren h) (ren f i)))
          p = cong (at-probe w) q
          r = sub-probe (chain f h) ρ
          x = g ((ρ · ren h) · ren f)
      in trans (merge (sub-probe f _) (sub-probe h ρ) (trans p r) x)
        (trans (sym (merge p r (trans p r) x)) (cong (subst F r) (adjust w g q p)))

    anchor : (α : Env X) → Table (world U α) → F α
    anchor α g = subst F (unit-at α) (g var)

    down : ∀ (w : World X) (ρ : Query w) → w ⇒ world U (at-probe w ρ)
    down w ρ = move ρ (λ _ → refl)

    recovers : ∀ w ρ (g : Table w) → anchor (at-probe w ρ) (restrict-to (down w ρ) g) ≡ g ρ
    recovers w ρ g =
      let p = sub-probe (down w ρ) var
          q = unit-at (at-probe w ρ)
      in trans (merge p q (trans p q) (g (var · ρ))) (adjust w g (unit-at ρ) (trans p q))

    module Fill {r φ} (b : Tube line r φ) where
      -- Decide the face after the probe. The wall in that probe
      -- cube can already be active when it is absent at w.
      read : ∀ α → Dim U → Active φ α → F α
      read α u p = anchor α (wall (box b (world U α)) u p)

      reply : ∀ w → Coord w → (ρ : Query w) → F (at-probe w ρ)
      reply w t ρ with active? φ (at-probe w ρ)
      ... | yes p = read (at-probe w ρ) (act-dim ρ t) p
      ... | no _ = cap (box b w) ρ

      here-at : ∀ w t p ρ → reply w t ρ ≡ wall (box b w) t p ρ
      here-at w t p ρ with active? φ (at-probe w ρ)
      ... | no n = abort (n (carry (down w ρ) φ p))
      ... | yes q = trans (cong (anchor _) (sym (wall-res b (down w ρ) {t} refl p q)))
                          (recovers w ρ (wall (box b w) t p))

      start-at : ∀ w ρ → reply w (start r w) ρ ≡ cap (box b w) ρ
      start-at w ρ with active? φ (at-probe w ρ)
      ... | no _ = refl
      ... | yes q =
        let f = down w ρ
            z = box b (world U (at-probe w ρ))
        in trans (cong (anchor _) (trans (cong (λ t → wall z t q) (at-source f r))
                              (trans (attach z q) (sym (base-res b f)))))
                 (recovers w ρ (cap (box b w)))

      related : ∀ {α β t u} (h : α ≡ β) → t ≡ u → ∀ p q →
                  subst F h (read α t p) ≡ read β u q
      related {α} {t = t} refl refl p q = cong (anchor α) (agree (box b (world U α)) t p q)

      respect : ∀ {w v} (f : w ⇒ v) {t u} → act-dim (ren f) t ≡ u → ∀ ρ →
                restrict-to f (reply w t) ρ ≡ reply v u ρ
      respect {w} {v} f {t} e ρ with active? φ (at-probe w (ρ · ren f)) | active? φ (at-probe v ρ)
      ... | yes p | yes q = related (sub-probe f ρ)
        (trans (sym (act-assoc ρ (ren f) t)) (cong (act-dim ρ) e)) p q
      ... | yes p | no n = abort (n (subst (Active φ) (sub-probe f ρ) p))
      ... | no n | yes q = abort (n (subst (Active φ) (sym (sub-probe f ρ)) q))
      ... | no _ | no _ = cong (λ g → g ρ) (base-res b f)

      solution : Filler b
      fill solution = reply
      same solution w = funext (start-at w)
      on-wall solution w t h = funext (here-at w t h)
      natural solution f {t} e = funext (respect f {t} e)

    whole : Kan line
    whole = Fill.solution

    -- The operation uses the supplied data, never a particular
    -- equality between them or a particular proof of activation.
    stable : Preserves (same-line line) whole whole
    stable {φ = φ} {b} {c} m w {t} refl = funext compare
      where
        compare : ∀ ρ → Fill.reply b w t ρ ≡ Fill.reply c w t ρ
        compare ρ with active? φ (at-probe w ρ)
        ... | no _ = cong (λ g → g ρ) (caps m w)
        ... | yes p = cong (anchor _) (walls m (world U (at-probe w ρ)) {act-dim ρ t} refl p p)

  -- A change of ambient names and a simultaneous change of
  -- dependent labels. This also covers evaluation after reindexing.
  module ChangeOf {X Y i j} (δ : X → Dim Y) (F : Env X → Set i)
                  (G : Env Y → Set j) (adapt : ∀ α → F (α · δ) → G α) where
    module L = Family F
    module N = Family G
    align : ∀ w ρ → at-probe (pull δ w) ρ ≡ at-probe w ρ · δ
    align w ρ = funext λ x → act-assoc ρ (env w) (δ x)

    write : ∀ w → L.Table (pull δ w) → N.Table w
    write w g ρ = adapt _ (subst F (align w ρ) (g ρ))

    conversion : Change (sub δ) L.line N.line
    apply conversion w _ = write w

    private
      commutes : ∀ {a b α β} (u : a ≡ α · δ) (v : b ≡ β · δ) (p : a ≡ b) (q : α ≡ β) x →
                 subst G q (adapt α (subst F u x)) ≡ adapt β (subst F v (subst F p x))
      commutes u v refl refl x = cong (λ e → adapt _ (subst F e x)) (env-set u v)

      reads : ∀ α g → N.anchor α (write (world U α) g) ≡ adapt α (L.anchor (α · δ) g)
      reads α g = trans
        (commutes (align (world U α) var) refl (unit-at (α · δ)) (unit-at α) (g var)) refl

    square : ∀ {w v} (f : w ⇒ v) g →
             N.restrict-to f (write w g) ≡ write v (L.restrict-to (pull-map δ f) g)
    square {w} {v} f g = funext λ ρ →
      commutes (align w (ρ · ren f)) (align v ρ) (sub-probe (pull-map δ f) ρ)
               (sub-probe f ρ) (g (ρ · ren f))

    module Check {r φ} {b : Tube L.line r φ} {c} (m : Matches conversion b c) where
      module Old = L.Fill b
      module New = N.Fill c

      at : ∀ w t ρ → write w (Old.reply (pull δ w) t) ρ ≡ New.reply w t ρ
      at w t ρ with active? φ (at-probe (pull δ w) ρ) | active? (restrict δ φ) (at-probe w ρ)
      ... | yes p | yes q =
        let α = at-probe w ρ
            z = world U α
            h = subst (Active φ) (align w ρ) p
            x = wall (box b (pull δ z)) (act-dim ρ t) h
        in trans (cong (adapt α) (Old.related (align w ρ) refl p h))
          (trans (sym (reads α x)) (cong (N.anchor α) (walls m z {act-dim ρ t} refl h q)))
      ... | yes p | no n = abort (n (restrict-side δ φ (world U (at-probe w ρ))
                                             (subst (Active φ) (align w ρ) p)))
      ... | no n | yes q = abort (n (subst (Active φ) (sym (align w ρ))
        (Pull.original {A = L.line} δ φ (world U (at-probe w ρ)) q)))
      ... | no _ | no _ = cong (λ h → h ρ) (caps m w)

    uniform : Preserves conversion L.whole N.whole
    uniform m w {t} refl = funext (Check.at m w t)
