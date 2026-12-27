{-# OPTIONS --safe --without-K #-}

-- A square checks whether a path fixing one reading can move
-- another. No univalence or discreteness assumption is needed.
module Cartesian.FourEdges where

open import Foundation
open import Cartesian.Faces using (Dim; end; var; act-dim; act-assoc; _·_; Cof; surface; at; join)
open import Cartesian.Uniform
open import Cartesian.Filling using (Box)
open import Cartesian.Kripke using (carry)
open import Cartesian.Anchored using (Joint; Separates)
open import PathRules using (Rules; module Derived)
open Box

module Probe (U : Set) where
  Query : World Bool → Set
  Query w = Names w → Dim U

  tables : ∀ {i j} {Z : Set i} → (Z → Set j) → Line Bool (i ⊔ j)
  El (tables {Z = Z} V) w _ = Σ Z λ z → Query w → V z
  res (tables V) f _ (z , g) = z , λ ρ → g (ρ · ren f)

  boundary : Cof Bool
  boundary = surface (join (at true true)
                       (join (at true false) (join (at false false) (at false true))))

  -- It suffices to observe the input at endpoint-valued probes.
  snap : ∀ {X : Set} → (X → Dim U) → X → Dim U
  snap ρ x = close (ρ x)
    where
      close : Dim U → Dim U
      close (end b) = end b
      close (var _) = end false

  -- A blank label at the cap lets the top-right comparison fix the
  -- entire cap while exchanging two distinct labels at the far end.
  private
    bit : Dim U → Bool
    bit (end true) = true
    bit _ = false

    paint : Dim U → Bool → ⊤ ⊎ Bool
    paint (end true) b = inr b
    paint _ _ = inl tt

    mark : ∀ w → Coord w → Side boundary w → Query w → ⊤ ⊎ Bool
    mark w t (inl _) ρ = paint (act-dim ρ t) (bit (act-dim ρ (env w false)))
    mark w t (inr _) ρ = paint (act-dim ρ t) false

    along : ∀ {w v : World Bool} (f : w ⇒ v) {t u} → act-dim (ren f) t ≡ u → ∀ (ρ : Query v) →
            act-dim (ρ · ren f) t ≡ act-dim ρ u
    along f {t} e ρ = trans (sym (act-assoc ρ (ren f) t)) (cong (act-dim ρ) e)

    move-mark : ∀ {w v} (f : w ⇒ v) {t u} → act-dim (ren f) t ≡ u → ∀ p ρ →
                mark w t p (ρ · ren f) ≡ mark v u (carry f boundary p) ρ
    move-mark {w} f {t} e (inl _) ρ =
      cong₂ paint (along f {t} e ρ) (cong bit (along f {env w false} (base f false) ρ))
    move-mark f {t} e (inr _) ρ = cong (λ r → paint r false) (along f {t} e ρ)

    snapped : ∀ w t p ρ → mark w t p (snap ρ) ≡ mark w t p ρ
    snapped w t p ρ = point p t
      where
        keep-bit : ∀ d → bit (act-dim (snap ρ) d) ≡ bit (act-dim ρ d)
        keep-bit (end _) = refl
        keep-bit (var x) with ρ x
        ... | end _ = refl
        ... | var _ = refl
        preserve : ∀ d b → paint (act-dim (snap ρ) d) b ≡ paint (act-dim ρ d) b
        preserve (end _) b = refl
        preserve (var x) b with ρ x
        ... | end _ = refl
        ... | var _ = refl
        point : ∀ q d → mark w d q (snap ρ) ≡ mark w d q ρ
        point (inl _) d = trans (preserve d _) (cong (paint (act-dim ρ d)) (keep-bit (env w false)))
        point (inr _) d = preserve d false

    paint-zero : ∀ w (p : Side boundary w) ρ → mark w (end false) p ρ ≡ inl tt
    paint-zero w (inl _) ρ = refl
    paint-zero w (inr _) ρ = refl

    opposite : ∀ {X} → _≡_ {A = Dim X} (end true) (end false) → ⊥
    opposite ()

  module Pattern (R : Rules) {i j} {Z : Set i} (V : Z → Set j)
                 (z : Z) (g : ⊤ ⊎ Bool → V z)
                 (turn : _≡_ {A = Joint V V} (z , g (inl tt) , g (inr true))
                                             (z , g (inl tt) , g (inr false))) where
    open Derived R using (funext)

    row : ∀ w t → Side boundary w → El (tables V) w t
    row w t p = z , g ∘ mark w t p

    private
      read : ∀ {a} → Dim U → V a → V a → V a
      read (end true) _ y = y
      read _ b _ = b

      sample : ∀ w t → Joint V V → El (tables V) w t
      sample w t (a , u , x) = a , λ ρ → read {a} (act-dim ρ t) u x

      graph : ∀ w t b → (z , (λ ρ → g (paint (act-dim ρ t) b))) ≡
        sample w t (z , g (inl tt) , g (inr b))
      graph w t b = cong (z ,_) (funext λ ρ → at-probe (act-dim ρ t))
        where
          at-probe : ∀ d → g (paint d b) ≡ read {z} d (g (inl tt)) (g (inr b))
          at-probe (end false) = refl
          at-probe (end true) = refl
          at-probe (var _) = refl

      corner : ∀ w t p q → row w t (inl p) ≡ row w t (inr q)
      corner w t p (inl q) = abort (opposite (trans (sym p) q))
      corner w t p (inr (inl q)) = cong (z ,_)
        (funext λ ρ → cong (λ d → g (paint (act-dim ρ t) (bit (act-dim ρ d)))) q)
      corner w t p (inr (inr q)) = trans
        (cong (z ,_) (funext λ ρ → cong (λ d → g (paint (act-dim ρ t) (bit (act-dim ρ d)))) q))
        (trans (graph w t true) (trans (cong (sample w t) turn) (sym (graph w t false))))

      consistent : ∀ w t p q → row w t p ≡ row w t q
      consistent w t (inl _) (inl _) = refl
      consistent w t (inl p) (inr q) = corner w t p q
      consistent w t (inr p) (inl q) = sym (corner w t q p)
      consistent w t (inr _) (inr _) = refl

    input : Tube (tables V) (end false) boundary
    cap (box input w) = z , λ _ → g (inl tt)
    wall (box input w) = row w
    attach (box input w) p = cong (z ,_) (funext λ ρ → cong g (paint-zero w p ρ))
    agree (box input w) = consistent w
    base-res input f = refl
    wall-res input {w} {v} f {t} {u} e p q = trans
      (cong (z ,_) (funext λ ρ → cong g (move-mark f {t} e p ρ)))
      (consistent v u (carry f boundary p) q)

    snapped-row : ∀ w t p ρ → snd (row w t p) (snap ρ) ≡ snd (row w t p) ρ
    snapped-row w t p ρ = cong g (snapped w t p ρ)

  choose : ∀ {i} {T : Set i} → T → T → T → ⊤ ⊎ Bool → T
  choose u x y (inl _) = u
  choose u x y (inr false) = x
  choose u x y (inr true) = y

  -- Project all four edges of one value, keeping both readings of
  -- each edge together. The four paths may move the tag separately.
  module Grid {i j} {Z : Set i} (V : Z → Set j) (a : Z) (v : Bool → Bool → V a) where
    hor ver : Bool → Joint V V
    hor b = a , v false b , v true b
    ver b = a , v b false , v b true

    private
      same-ends : Joint V V → Set j
      same-ends (_ , x , y) = x ≡ y

    force : ∀ z x y →
      ver false ≡ (z , x , x) → hor false ≡ (z , x , x) → ver true ≡ (z , x , x) →
      hor true ≡ (z , x , y) → x ≡ y
    force z x y l b r t = subst same-ends t
      (trans (sym (subst same-ends (sym l) refl))
        (trans (subst same-ends (sym b) refl) (subst same-ends (sym r) refl)))

  module Read (R : Rules) {i j} {Z : Set i} (V : Z → Set j)
              (b : Tube (tables V) (end false) boundary) (d : Filler b) where
    open Derived R using (funext)

    horizontal vertical : Bool → World Bool
    horizontal u = world ⊤ λ { false → var tt ; true → end u }
    vertical u = world ⊤ λ { false → end u ; true → var tt }

    private
      result = fill d generic (end true)
      xy : Bool → Bool → Query generic
      xy a c false = end a
      xy a c true = end c
      corners : Bool → Bool → V (fst result)
      corners a c = snd result (xy a c)
      module G = Grid V (fst result) corners
      edge : ∀ w p → res (tables V) (to w) {end true} refl result ≡ wall (box b w) (end true) p
      edge w p = trans (natural d (to w) {end true} refl) (on-wall d w (end true) p)
      ends : ∀ {w} → Names w ≡ ⊤ → El (tables V) w (end true) → Joint V V
      ends refl (z , g) = z , g (λ _ → end false) , g (λ _ → end true)

      from-h : ∀ a c → corners a c ≡ snd result ((λ _ → end a) · env (horizontal c))
      from-h a c = cong (snd result) (funext λ { false → refl ; true → refl })

      from-v : ∀ a c → corners a c ≡ snd result ((λ _ → end c) · env (vertical a))
      from-v a c = cong (snd result) (funext λ { false → refl ; true → refl })

    seen-h : ∀ a → Side boundary (horizontal a) → Joint V V
    seen-h a p = ends {horizontal a} refl (wall (box b (horizontal a)) (end true) p)

    seen-v : ∀ a → Side boundary (vertical a) → Joint V V
    seen-v a p = ends {vertical a} refl (wall (box b (vertical a)) (end true) p)

    private
      hor : ∀ a p → G.hor a ≡ seen-h a p
      hor a p = trans (cong (fst result ,_) (cong₂ _,_ (from-h false a) (from-h true a)))
        (cong (ends {horizontal a} refl) (edge (horizontal a) p))
      ver : ∀ a p → G.ver a ≡ seen-v a p
      ver a p = trans (cong (fst result ,_) (cong₂ _,_ (from-v a false) (from-v a true)))
        (cong (ends {vertical a} refl) (edge (vertical a) p))

    force : ∀ z x y →
      seen-v false (inr (inr (inl refl))) ≡ (z , x , x) →
      seen-h false (inr (inl refl)) ≡ (z , x , x) →
      seen-v true (inr (inr (inr refl))) ≡ (z , x , x) →
      seen-h true (inl refl) ≡ (z , x , y) → x ≡ y
    force z x y l k r t = G.force z x y (trans (ver false _) l) (trans (hor false _) k)
      (trans (ver true _) r) (trans (hor true _) t)

  necessary : ∀ {i j} {Z : Set i} (R : Rules) (V : Z → Set j) → Kan (tables V) → Separates V V
  necessary R V K z u x y e = Read.force R V b (K b) z x y refl refl refl refl
    where
      b = Pattern.input R V z (choose u x y) (sym e)
