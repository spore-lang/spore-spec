{-# OPTIONS --safe --without-K #-}

-- The singular construction on an entire type family, including
-- the varying environment, filling coordinate and function domain.
module Cartesian.FamilySpace where

open import Foundation hiding (map)
open import Cartesian.Faces using (Dim; end; var; bound; free; _+ᵈ_; act-dim; embed; lift)
open import Cartesian.Filling using (Box)
open import Cartesian.Uniform hiding (back)
open import Cartesian.Higher using (Iso; iso)
open import Cartesian.Container using (IsSet; module SetRules)
open import Cartesian.Singular using (module Cubes; module Orders)
open import PathRules using (Rules; module Derived)
open Box

module Space (R : Rules) {k} (I : Set k) (ends : Bool → I) (shrink : ∀ s → ends false ≡ s) where
  open Derived R using (funext)
  open Cubes R I ends shrink hiding (substitute; represent)
  private
    variable
      X Y : Set

  Context : Set → Set k
  Context X = Shape X × I

  local : (w : World X) → Coord w → Shape (Names w) → Context X
  local w t p = specialize (env w) p , coord-at p t

  change : (X → Dim Y) → Context Y → Context X
  change δ (p , s) = specialize δ p , s

  -- Only the base cube is contractible. In particular different
  -- transports in the universe are not identified by this lemma.
  center : Context X
  center = origin , ends false

  path : (a b : Context X) → a ≡ b
  path a b = trans (sym (to-point a)) (to-point b)
    where
      to-point : ∀ a → center ≡ a
      to-point (p , s) = cong₂ _,_ (contract p) (shrink s)

  unique : IsSet (Context X)
  unique = SetRules.prop R path

  module Family {X : Set} {i} (F : Context X → Set i) where
    move-to : ∀ {a b} → F a → F b
    move-to {a} {b} = subst F (path a b)

    along : ∀ {a b} (e : a ≡ b) x → move-to x ≡ subst F e x
    along e x = cong (λ p → subst F p x) (unique _ e)

    stays : ∀ {a} (x : F a) → move-to x ≡ x
    stays x = along refl x

    twice : ∀ {a} b {c} (x : F a) → move-to {b} {c} (move-to x) ≡ move-to x
    twice {a} b {c} x = fold (path a b) (path b c) x
      where
        fold : ∀ {a b c} (e : a ≡ b) (d : b ≡ c) (z : F a) →
               subst F d (subst F e z) ≡ move-to z
        fold refl refl z = sym (stays z)

    line : Line X (k ⊔ i)
    El line w t = (p : Shape (Names w)) → F (local w t p)
    res line f e g p = move-to (g (specialize (ren f) p))

    -- Transport inside a section recovers its value at any other
    -- valuation. This does not assert that any two sections agree.
    at-any : ∀ w t (g : El line w t) p q → move-to (g p) ≡ g q
    at-any w t g p q = follow (trans (sym (contract p)) (contract q))
      where
        follow : ∀ {q} → p ≡ q → move-to (g p) ≡ g q
        follow refl = stays (g p)

    compare : ∀ w t (g : El line w t) p q {b} → move-to {b = b} (g p) ≡ move-to (g q)
    compare w t g p q = trans (sym (twice (local w t q) (g p))) (cong move-to (at-any w t g p q))

    -- A representative keeps the full space at any chosen valuation.
    represent : ∀ w t p → Iso (F (local w t p)) (El line w t)
    represent w t p = iso (λ x _ → move-to x) (λ g → g p) stays
                          (λ g → funext λ q → at-any w t g p q)

    module Higher w t p = Orders (represent w t p)

    -- In this image every restriction is an equivalence. The inverse
    -- need not be an inverse of the underlying substitution of names.
    restriction-iso : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u) →
                      Iso (El line w t) (El line v u)
    restriction-iso {w} {v} f {t} {u} e =
      iso (res line f {t} {u} e) (λ g _ → move-to (g origin))
        (λ g → funext λ p → trans (twice (local v u origin) (g (specialize (ren f) origin)))
                                  (at-any w t g _ p))
        (λ g → funext λ p → trans (twice (local w t (specialize (ren f) p)) (g origin))
                                  (at-any v u g origin p))

    laws : Laws line
    unit laws w t g = funext λ p → stays (g p)
    comp laws {w} {v} f g {t} {u} e d h = funext λ p →
      trans (twice (local v u (specialize (ren g) p)) (h (specialize (ren f) (specialize (ren g) p))))
            (compare w t h _ _)

    -- Read a single section at the fresh name in two ways. The
    -- change of valuations may identify names or choose endpoints.
    private
      specialize-pair : ∀ w (s t : Coord w) (g : El line (fresh w) (var (bound tt)))
                        (x : El line w s) (y : El line w t) →
                        res line (use {w = w} s) {var (bound tt)} refl g ≡ x →
                        res line (use {w = w} t) {var (bound tt)} refl g ≡ y →
                        (λ p → move-to (x p)) ≡ y
      specialize-pair w s t g x y h l = funext λ p →
        let at = λ u → specialize (ren (use {w = w} u)) p in
        trans (cong move-to (sym (cong (λ a → a p) h)))
          (trans (twice (local w s p) (g (at s)))
            (trans (compare (fresh w) (var (bound tt)) g (at s) (at t)) (cong (λ a → a p) l)))

    whole : Kan line
    fill (whole b) w t p = move-to (cap (box b w) p)
    same (whole b) w = funext λ p → stays (cap (box b w) p)
    on-wall (whole {r = r} {φ} b) w t h =
      let s = start r w
          z = var (bound tt)
          q = extend φ w h
      in specialize-pair w s t (wall (box b (fresh w)) z q) (cap (box b w)) (wall (box b w) t h)
           (trans (wall-res b (use {w = w} s) {z} refl q h) (attach (box b w) h))
           (wall-res b (use {w = w} t) {z} refl q h)
    natural (whole {r = r} b) {w} {v} f {t} {u} e = funext λ p →
      let x = cap (box b w) (specialize (ren f) p) in
      trans (twice (local w t (specialize (ren f) p)) x)
        (trans (sym (twice (local v (start r v) p) x)) (cong move-to (cong (λ g → g p) (base-res b f))))

    -- Every filler in this presentation gives the same answers.
    determined : ∀ {r φ} (b : Tube line r φ) (d : Filler b) w t →
                 fill (whole b) w t ≡ fill d w t
    determined {r} b d w t =
      let s = start r w
          z = var (bound tt)
      in specialize-pair w s t (fill d (fresh w) z) (cap (box b w)) (fill d w t)
           (trans (natural d (use {w = w} s) {z} refl) (same d w)) (natural d (use {w = w} t) {z} refl)

  module Reindex {X Y : Set} {i} (F : Context X → Set i) (δ : X → Dim Y) where
    module L = Family F
    δ′ = change δ
    module N = Family (F ∘ δ′)

    -- Recompute the family in the new context, not just a pullback
    -- of a selected answer. Both paths lie in the old base cube.
    compatible : ∀ {a b} (x : F (δ′ a)) → N.move-to {a} {b} x ≡ L.move-to x
    compatible {a} {b} x = compare-paths (path a b) x
      where
        compare-paths : ∀ {a b} (p : a ≡ b) (x : F (δ′ a)) → subst (F ∘ δ′) p x ≡ L.move-to x
        compare-paths refl x = sym (L.stays x)

    map : Change (sub δ) L.line N.line
    apply map w e g p = L.move-to (g p)

    square : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u)
             (g : El L.line (pull δ w) t) →
             res N.line f {t} e (apply map w {t} refl g) ≡ apply map v {u} refl (res L.line (pull-map δ f) {t} e g)
    square {w} {v} f {t} {u} e g = funext λ p →
      let q = specialize (ren f) p in
      trans (compatible {local w t q} {local v u p} _)
        (trans (L.twice (δ′ (local w t q)) (g q)) (sym (L.twice (local (pull δ v) u p) (g q))))

    uniform : Preserves map L.whole N.whole
    uniform {r} {b = b} {c} m w {t} {u} e = funext λ p →
      let x = cap (box b (pull δ w)) p
          q = local w (start (act-dim δ r) w) p
      in trans (L.twice (local (pull δ w) t p) x)
           (trans (sym (L.twice (δ′ q) x))
             (trans (sym (compatible {q} {local w u p} (L.move-to x)))
                    (cong N.move-to (cong (λ g → g p) (caps m w)))))

    module Tubes = ChangeTube {P = L.line} {Q = N.line} δ map square
    substitute = Tubes.substitute {K = L.whole} {L = N.whole} uniform
    new-wall = Tubes.on-restricted-wall {K = L.whole} {L = N.whole} uniform

  -- A single space-valued universe per level. A code at the generic
  -- extended cube represents a whole family, including its time axis.
  module Universe (i : Level) where
    module U (X : Set) = Family {X} (λ _ → Set i)
    Code : Set → Set (k ⊔ lsuc i)
    Code X = El (U.line X) (fresh generic) (var (bound tt))

    private
      extend-at : Context X → Shape (⊤ +ᵈ X)
      extend-at (p , s) (bound _) = s
      extend-at (p , s) (free x) = p x

    classify : (Context X → Set i) → Code X
    classify F p = F (p ∘ free , p (bound tt))

    realize : Code X → Context X → Set i
    realize c a = c (extend-at a)

    round : Iso (Context X → Set i) (Code X)
    round {X} = iso classify realize (λ _ → refl)
      (λ c → funext λ p → cong c (funext (eta p)))
      where
        eta : ∀ (p : Shape (⊤ +ᵈ X)) v → extend-at (p ∘ free , p (bound tt)) v ≡ p v
        eta p (bound tt) = refl
        eta p (free x) = refl

    module AllOrders (X : Set) = Orders (round {X})

    -- Pull back the actual code at the fresh name, independently
    -- of the implementation of the family filler.
    module PullCode {X Y} (δ : X → Dim Y) where
      module M = Reindex {X} (λ _ → Set i) δ
      v : World Y
      v = fresh generic
      w = pull δ v
      name = var {X = ⊤ +ᵈ Y} (bound tt)

      step : fresh (generic {X = X}) ⇒ w
      ren step = lift δ
      base step x = natural-name (δ x)
        where
          natural-name : ∀ d → embed d ≡ act-dim (env v) d
          natural-name (end _) = refl
          natural-name (var _) = refl

      restrict-code : Code X → Code Y
      restrict-code c = apply M.map v {name} refl (res (U.line X) step {var (bound tt)} refl c)

      private
        fixed-value : ∀ {a b : Context X} (e : a ≡ b) (T : Set i) → subst (λ _ → Set i) e T ≡ T
        fixed-value refl T = refl

        on-name : ∀ (p : Shape (Names v)) d →
                  coord-at p (embed d) ≡ coord-at (p ∘ free) d
        on-name p (end _) = refl
        on-name p (var _) = refl

      stable : ∀ F → restrict-code (classify F) ≡ classify (F ∘ change δ)
      stable F = funext λ p →
        let q = specialize (lift δ) p
            a = local (fresh generic) (var (bound tt)) q
            b = local w name p
            c = change δ (local v name p)
        in trans (fixed-value (path b c) _)
          (trans (fixed-value (path a b) _)
            (cong (λ s → F (s , p (bound tt))) (funext λ x → on-name p (δ x))))
