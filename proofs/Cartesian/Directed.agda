{-# OPTIONS --safe --without-K #-}

-- Separate the Cartesian coordinate that is being filled from the
-- external action of a substitution. A chart can lose information.
module Cartesian.Directed where

open import Foundation
open import Cartesian.Faces using (Dim; var; end; bound; act-dim; embed; act-assoc)
open import Cartesian.Uniform
open import Cartesian.Kripke using (module Category)
open import Cartesian.Filling using (Box)
import Cartesian.Higher as H
open import Cartesian.Strings using (Base)
open import Cartesian.FamilySpace using (module Space)
open import Cartesian.Singular using (module Cubes; module CodePaths)
open import PathRules using (Rules; module Derived)
open Box

-- Using a name introduced solely to compare walls must not itself
-- change the external transition. This leaves the action on the old
-- names unconstrained, including name identifications and endpoints.
record Chart {a b} (C : Base a b) (X : Set) : Set (lsuc lzero ⊔ a ⊔ b) where
  open Base C renaming (unit to one)
  field
    site : World X → Point
    step : ∀ {w v} → w ⇒ v → Hom (site w) (site v)
    identity : ∀ w → step (keep w) ≡ one (site w)
    compose : ∀ {w v z} (f : w ⇒ v) (g : v ⇒ z) → step (chain f g) ≡ step f ∙ step g
    fresh-axis : ∀ w (s t : Coord w) → step (use {w = w} s) ≡ step (use {w = w} t)
open Chart public

record Diagram {a b k} (C : Base a b) (Θ : Set k) (i : Level) : Set (a ⊔ b ⊔ k ⊔ lsuc i) where
  open Base C renaming (unit to one)
  field
    Val : Point → Θ → Set i
    send : ∀ {c d} → Hom c d → ∀ θ → Val c θ → Val d θ
    unchanged : ∀ c θ x → send (one c) θ x ≡ x
    twice : ∀ {c d e} (f : Hom c d) (g : Hom d e) θ x →
            send g θ (send f θ x) ≡ send (f ∙ g) θ x
open Diagram public

-- Pulling back an environment preserves the chart, even on names
-- that were not in the image of the given map.
module Restrict (R : Rules) {a b X Y} {C : Base a b} (J : Chart C X) (δ : X → Dim Y) where
  open Derived R using (funext)

  private
    module Weak (w : World Y) where
      v = pull δ w
      lift-base : ∀ d → act-dim var (start d (fresh w)) ≡ embed {⊤} (start d w)
      lift-base (end _) = refl
      lift-base (var x) = id-dim (embed (env w x))

      weak : pull δ (fresh w) ⇒ fresh v
      ren weak = var
      base weak x = lift-base (δ x)

      factor : ∀ s → chain weak (use s) ≡ pull-map δ (use {w = w} s)
      factor s = cong (move _) (funext paths)
        where
          paths : ∀ x → base (chain weak (use s)) x ≡ base (pull-map δ (use {w = w} s)) x
          paths x with δ x
          ... | end _ = refl
          ... | var y with env w y
          ...   | end _ = refl
          ...   | var _ = refl

    open Category.Reindex R δ using (keeps; chains)

  chart : Chart C Y
  site chart = site J ∘ pull δ
  step chart f = step J (pull-map δ f)
  identity chart w = trans (cong (step J) (keeps w)) (identity J (pull δ w))
  compose chart f g = trans (cong (step J) (sym (chains f g))) (compose J (pull-map δ f) (pull-map δ g))
  fresh-axis chart w s t =
    let open Weak w in trans (cong (step J) (sym (factor s)))
      (trans (compose J weak (use s))
        (trans (cong (Base._∙_ C (step J weak)) (fresh-axis J v s t))
          (trans (sym (compose J weak (use t))) (cong (step J) (factor t)))))

module Model (R : Rules) {k} (I : Set k) (ends : Bool → I) (shrink : ∀ s → ends false ≡ s)
             {a b} (C : Base a b) where
  open Derived R using (funext)
  open Base C using (Hom; Point)
  open Cubes R I ends shrink using (Shape; specialize)
  open Space R I ends shrink using (Context; local; path; change; module Family; module Reindex)

  module Realize {X i} (J : Chart C X) (D : Diagram C (Context X) i) where
    open Diagram D renaming (Val to F; send to act; unchanged to idle; twice to joined)
    module V c = Family (F c)

    -- A map between families commutes with transport along the
    -- actual path of parameters, regardless of its pointwise fibres.
    commutes : ∀ {c d} (f : Hom c d) {r t} (x : F c r) →
               V.move-to d {b = t} (act f r x) ≡ act f t (V.move-to c x)
    commutes f {r} {t} x = along (path r t) x
      where
        along : ∀ {r t} (p : r ≡ t) (x : F _ r) →
                subst (F _) p (act f r x) ≡ act f t (subst (F _) p x)
        along refl x = refl

    object : Line X (k ⊔ i)
    El object w = El (V.line (site J w)) w
    res object {w} {v} f {t} {u} e g p =
      act (step J f) (local v u p) (V.move-to (site J w) (g (specialize (ren f) p)))

    laws : Laws object
    unit laws w t g = funext λ p →
      trans (cong (λ h → act h _ _) (identity J w))
        (trans (idle (site J w) (local w t p) _) (V.stays (site J w) (g p)))
    comp laws {w} {v} {z} f g {s} {t} {u} e d h = funext λ p →
      let q = specialize (ren g) p
          x = h (specialize (ren f) q)
          r = local z u p
          α = step J f
          β = step J g
      in trans (cong (act β r) (commutes α {local v t q} _))
        (trans (joined α β r _)
          (trans (cong (λ m → act m r _) (sym (compose J f g)))
            (cong (act (step J (chain f g)) r)
              (trans (V.twice (site J w) (local v t q) x) (V.compare (site J w) w s h _ _)))))

    private
      specialize-pair : ∀ w (s t : Coord w) (g : El object (fresh w) (var (bound tt)))
                        (x : El object w s) (y : El object w t) →
                        res object (use {w = w} s) {var (bound tt)} refl g ≡ x →
                        res object (use {w = w} t) {var (bound tt)} refl g ≡ y →
                        (λ p → V.move-to (site J w) (x p)) ≡ y
      specialize-pair w s t g x y h l = funext λ p →
        let at = λ u → specialize (ren (use {w = w} u)) p
            r = local w t p
            c = site J (fresh w)
            α = step J (use {w = w} s)
            β = step J (use {w = w} t)
        in trans (cong (V.move-to (site J w)) (sym (cong (λ a → a p) h)))
          (trans (commutes α {local w s p} _)
            (trans (cong (λ m → act m r _) (fresh-axis J w s t))
              (trans (cong (act β r) (trans (V.twice c (local w s p) (g (at s)))
                (V.compare c (fresh w) (var (bound tt)) g (at s) (at t)))) (cong (λ a → a p) l))))

    whole : Kan object
    fill (whole b) w t p = V.move-to (site J w) (cap (box b w) p)
    same (whole b) w = funext λ p → V.stays (site J w) (cap (box b w) p)
    on-wall (whole {r = r} {φ} b) w t h =
      let s = start r w
          z = var (bound tt)
          q = extend φ w h
      in specialize-pair w s t (wall (box b (fresh w)) z q) (cap (box b w)) (wall (box b w) t h)
           (trans (wall-res b (use {w = w} s) {z} refl q h) (attach (box b w) h))
           (wall-res b (use {w = w} t) {z} refl q h)
    natural (whole {r = r} b) {w} {v} f {t} {u} e = funext λ p →
      let q = specialize (ren f) p
          c = site J w
          d = site J v
          x = cap (box b w) q
          α = step J f
      in trans (cong (act α (local v u p))
          (trans (V.twice c (local w t q) x) (sym (V.twice c (local v (start r v) p) x))))
        (trans (sym (commutes α {local v (start r v) p} _))
               (cong (V.move-to d) (cong (λ g → g p) (base-res b f))))

    determined : ∀ {r φ} (b : Tube object r φ) (d : Filler b) w t →
                 fill (whole b) w t ≡ fill d w t
    determined {r} b d w t =
      let s = start r w
          z = var (bound tt)
      in specialize-pair w s t (fill d (fresh w) z) (cap (box b w)) (fill d w t)
           (trans (natural d (use {w = w} s) {z} refl) (same d w))
           (natural d (use {w = w} t) {z} refl)

    -- Any natural global element supplies a genuine tube. Its
    -- restriction to a cube computes the filler of this tube.
    module Global (g : ∀ c θ → F c θ)
                  (acts : ∀ {c d} (u : Hom c d) θ → act u θ (g c θ) ≡ g d θ) where
      section : ∀ w t → El object w t
      section w t p = g (site J w) (local w t p)

      carried : ∀ c {s t} (q : s ≡ t) → subst (F c) q (g c s) ≡ g c t
      carried c refl = refl

      compatible : ∀ {w v} (f : w ⇒ v) {t u} e →
                   res object f {t} {u} e (section w t) ≡ section v u
      compatible {w} {v} f {t} {u} e = funext λ p →
        let h = local v u p
            q = path (local w t (specialize (ren f) p)) h
        in trans (cong (act (step J f) h) (carried (site J w) q)) (acts (step J f) h)

      input : ∀ r φ → Tube object r φ
      cap (box (input r φ) w) = section w (start r w)
      wall (box (input r φ) w) t _ = section w t
      attach (box (input r φ) w) p = refl
      agree (box (input r φ) w) t p q = refl
      base-res (input r φ) {w} f = compatible f {start r w} (at-source f r)
      wall-res (input r φ) f {t} e p q = compatible f {t} e

      retained : ∀ r φ w t → fill (whole (input r φ)) w t ≡ section w t
      retained r φ w t = funext λ p →
        carried (site J w) (path (local w (start r w) p) (local w t p))

  -- The substituted action is obtained by precomposing each
  -- individual space. No cartesian filler is part of this input.
  reindexD : ∀ {X Y i} → (X → Dim Y) → Diagram C (Context X) i → Diagram C (Context Y) i
  Val (reindexD δ D) c θ = Val D c (change δ θ)
  send (reindexD δ D) f θ = send D f (change δ θ)
  unchanged (reindexD δ D) c θ = unchanged D c (change δ θ)
  twice (reindexD δ D) f g θ = twice D f g (change δ θ)

  module Again {X Y i} (J : Chart C X) (D : Diagram C (Context X) i) (δ : X → Dim Y) where
    module L = Realize J D
    module P = Restrict R J δ
    module N = Realize P.chart (reindexD δ D)
    module AtSite c = Reindex (Val D c) δ
    δ′ = change δ

    comparison : Change (sub δ) L.object N.object
    apply comparison w e g p = L.V.move-to (site P.chart w) (g p)

    square : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u)
             (g : El L.object (pull δ w) t) →
             res N.object f {t} e (apply comparison w {t} refl g) ≡
             apply comparison v {u} refl (res L.object (pull-map δ f) {t} e g)
    square {w} {v} f {t} {u} e g = funext λ p →
      let c = site P.chart w
          α = step P.chart f
          q = specialize (ren f) p
      in trans (cong (send D α (δ′ (local v u p)))
          (trans (AtSite.compatible c {local w t q} {local v u p} _)
            (trans (L.V.twice c (δ′ (local w t q)) (g q))
                   (sym (L.V.twice c (local (pull δ v) u p) (g q))))))
        (sym (L.commutes α {local (pull δ v) u p} _))

    uniform : Preserves comparison L.whole N.whole
    uniform {r} {b = b} {c} m w {t} {u} e = funext λ p →
      let x = cap (box b (pull δ w)) p
          q = local w (start (act-dim δ r) w) p
          a = site P.chart w
      in trans (L.V.twice a (local (pull δ w) t p) x)
           (trans (sym (L.V.twice a (δ′ q) x))
             (trans (sym (AtSite.compatible a {q} {local w u p} (L.V.move-to a x)))
                    (cong (N.V.move-to a) (cong (λ g → g p) (caps m w)))))

    module Tubes = ChangeTube {P = L.object} {Q = N.object} δ comparison square
    substitute = Tubes.substitute {K = L.whole} {L = N.whole} uniform
    new-wall = Tubes.on-restricted-wall {K = L.whole} {L = N.whole} uniform

  -- Turn a classifier of whole diagrams into a universe of lines.
  -- Its codes, like all other objects, are subjected to the actual
  -- restriction and to the separately computed change of base.
  module Classify {i j l} (T : Set l) (F : T → Point → Set i) (U : Diagram C ⊤ j)
                  (write : T → ∀ c → Val U c tt) (read : ∀ c → Val U c tt → Set i)
                  (projects : ∀ A {c d} (p : Hom c d) → send U p tt (write A c) ≡ write A d)
                  (round : ∀ A c → read c (write A c) ≡ F A c) where
    universe : ∀ X → Diagram C (Context X) j
    Val (universe X) c _ = Val U c tt
    send (universe X) p _ = send U p tt
    unchanged (universe X) c _ = unchanged U c tt
    twice (universe X) p q _ = twice U p q tt

    module Over {X} (J : Chart C X) where
      module U-line = Realize J (universe X)
      module FamilyCode (A : Context X → T) =
        U-line.Global (λ c θ → write (A θ) c) (λ p θ → projects (A θ) p)

      code : (Context X → T) → ∀ w t → El U-line.object w t
      code = FamilyCode.section

      natural-code : ∀ A {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u) →
                     res U-line.object f {t} e (code A w t) ≡ code A v u
      natural-code A f {t} e = FamilyCode.compatible A f {t} e

      decode : ∀ w t → El U-line.object w t → Set (k ⊔ i)
      decode w t g = (p : Shape (Names w)) → read (site J w) (g p)

      realizes : ∀ A w t → decode w t (code A w t) ≡
                 ((p : Shape (Names w)) → F (A (local w t p)) (site J w))
      realizes A w t = cong (λ (G : Shape (Names w) → Set i) → ∀ p → G p)
                            (funext λ p → round (A (local w t p)) (site J w))

    module PullCode {X Y} (J : Chart C X) (δ : X → Dim Y) where
      module P = Restrict R J δ
      module M = Again J (universe X) δ

      stable : ∀ A w t →
               apply M.comparison w {t} refl (Over.code J A (pull δ w) t) ≡
               Over.code P.chart (A ∘ change δ) w t
      stable A w t = funext λ p →
        Over.FamilyCode.carried J A (site P.chart w)
          (path (local (pull δ w) t p) (change δ (local w t p)))

    -- Lift the local classification of equivalences to arbitrary
    -- sections of the universe, with its computation on decoded values.
    module Univalence {h} (E : ∀ c → Val U c tt → Val U c tt → Set h)
                      (eq : ∀ c X Y → H.Iso (X ≡ Y) (E c X Y))
                      (act : ∀ c X Y → E c X Y → read c X → read c Y)
                      (computes : ∀ c X Y e x →
                        subst (read c) (H.decode (eq c X Y) e) x ≡ act c X Y e x)
                      {X} (J : Chart C X) (w : World X) (t : Coord w) where
      open Over J
      c = site J w
      Code = El U-line.object w t
      open CodePaths R (Shape (Names w)) (Val U c tt) (read c) (E c)
                     (eq c) (act c) (computes c) public using (Equiv; module Pair)
