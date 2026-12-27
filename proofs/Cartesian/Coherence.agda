{-# OPTIONS --safe --without-K #-}

-- Align paths between consecutive observations. The chosen witness for a
-- higher stage may have to change, even when its endpoints do not.
module Cartesian.Coherence where

open import Foundation
open import PathRules using (Rules; module Derived)

private
  variable
    i j k : Level
    A : Set i
    B : Set j
    C : Set k

-- Only loops at actual values must lift. This asks for no new value in
-- the domain and makes no assertion about uniqueness of lifts.
Lifts : (A → B) → Set _
Lifts {A = A} f = (x : A) (p : f x ≡ f x) → Σ (x ≡ x) λ q → cong f q ≡ p

identity-lifts : Lifts (id {A = A})
identity-lifts x p = p , same p
  where
    same : ∀ {y} (q : x ≡ y) → cong id q ≡ q
    same refl = refl

private
  cancel : {x y : A} (p : x ≡ y) → trans (sym p) p ≡ refl
  cancel refl = refl

  compose : ∀ (g : B → C) (f : A → B) {x y} (p : x ≡ y) →
            cong g (cong f p) ≡ cong (λ z → g (f z)) p
  compose g f refl = refl

module Functions (R : Rules) where
  open Derived R using (funext)

  module Paths {i j} {X : Set i} {Y : X → Set j} (f : (x : X) → Y x) where
    private
      F = (x : X) → Y x
      Graph = (x : X) → Σ (Y x) (f x ≡_)
      start : Graph
      start x = f x , refl
      forget : Graph → F
      forget v x = fst (v x)

    point : ∀ {g : F} → f ≡ g → (x : X) → f x ≡ g x
    point p x = cong (λ k → k x) p

    -- Plain funext need not compute. Apply it to the graph of a family
    -- of paths and project, so evaluation recovers each prescribed path.
    realize : ∀ {g : F} (h : ∀ x → f x ≡ g x) →
              Σ (f ≡ g) λ p → ∀ x → point p x ≡ h x
    realize {g} h = cong forget edge , evaluate edge
      where
        single : ∀ x {y} (a : f x ≡ y) → start x ≡ (y , a)
        single x refl = refl

        edge : start ≡ (λ x → g x , h x)
        edge = funext (λ x → single x (h x))

        evaluate : ∀ {v : Graph} (p : start ≡ v) x → point (cong forget p) x ≡ snd (v x)
        evaluate refl x = refl

    unique : ∀ {g : F} (p q : f ≡ g) → (∀ x → point p x ≡ point q x) → p ≡ q
    unique p q h = trans (sym (recover p)) (trans (cong restore (funext h)) (recover q))
      where
        loop : f ≡ f
        loop = funext (λ _ → refl)
        restore : ∀ {g : F} → (∀ x → f x ≡ g x) → f ≡ g
        restore k = trans (sym loop) (funext k)
        recover : ∀ {g : F} (e : f ≡ g) → restore (point e) ≡ e
        recover refl = cancel loop

  branches : {X : Set} {f : A → B} → Lifts f → Lifts (λ (k : X → A) → f ∘ k)
  branches {X = X} {f = f} lift k p = q , Paths.unique (f ∘ k) _ _ λ x →
    trans (compose (λ a → a x) (λ v → f ∘ v) q)
      (trans (sym (compose f (λ v → v x) q))
             (trans (cong (cong f) (snd chosen x)) (snd (one x))))
    where
      one = λ x → lift (k x) (Paths.point (f ∘ k) p x)
      chosen = Paths.realize k (λ x → fst (one x))
      q = fst chosen

-- A loop in a sum over a set may move the fibre, but its path in the
-- base is refl. Retain the entire fibre loop, including higher information.
module Sum {i j} {S : Set} (unique : ∀ {s t : S} (p q : s ≡ t) → p ≡ q)
           {Y : S → Set i} {Z : S → Set j} (f : ∀ s → Y s → Z s) where
  private
    tag : (s : S) → Z s → Σ S Z
    tag s z = s , z

    total : Σ S Y → Σ S Z
    total (s , y) = s , f s y

    module Fibre (s : S) (z : Z s) where
      pair-path : ∀ {t} {w : Z t} (e : s ≡ t) → subst Z e z ≡ w → (s , z) ≡ (t , w)
      pair-path refl u = cong (tag s) u

      factor : ∀ {b} (p : tag s z ≡ b) →
               Σ (s ≡ fst b) λ e → Σ (subst Z e z ≡ snd b) λ u → pair-path e u ≡ p
      factor refl = refl , refl , refl

      loop : (p : tag s z ≡ tag s z) → Σ (z ≡ z) λ u → cong (tag s) u ≡ p
      loop p with factor p
      ... | e , u , r with unique e refl
      ... | refl = u , r

  lift : (∀ s → Lifts (f s)) → Lifts total
  lift l (s , y) p with Fibre.loop s (f s y) p
  ... | u , r with l s y u
  ... | q , eq = cong (s ,_) q ,
    trans (compose total (s ,_) q)
      (trans (sym (compose (tag s) (f s) q))
             (trans (cong (cong (tag s)) eq) r))

private
  right : ∀ {x y : A} (p : x ≡ y) → trans p refl ≡ p
  right refl = refl

  -- An existing path between the upper endpoints lets us reduce the
  -- lifting problem to a loop, with no surjectivity on points.
  adjust : {f : A → B} → Lifts f → ∀ {x y} → x ≡ y → ∀ {u v}
           (a : f x ≡ u) (b : f y ≡ v) (p : u ≡ v) →
           Σ (x ≡ y) λ q → trans a p ≡ trans (cong f q) b
  adjust l {x} refl refl refl p with l x p
  ... | q , h = q , trans (sym h) (sym (right _))

module Tower (R : Rules) {i} (V : ℕ → Set i) (d : ∀ n → V (suc n) → V n) where
  open Functions R
  Seq = (n : ℕ) → V n
  Edge : Seq → Set i
  Edge x = ∀ n → d n (x (suc n)) ≡ x n

  module Align {x y : Seq} (a : Edge x) (b : Edge y)
               (same : ∀ n → x n ≡ y n) (lift : ∀ n → Lifts (d n)) where
    Square : ∀ n → x n ≡ y n → x (suc n) ≡ y (suc n) → Set i
    Square n p q = trans (a n) p ≡ trans (cong (d n) q) (b n)

    step : ∀ n p → Σ (x (suc n) ≡ y (suc n)) (Square n p)
    step n = adjust (lift n) (same (suc n)) (a n) (b n)

    paths : ∀ n → x n ≡ y n
    paths zero = same zero
    paths (suc n) = fst (step n (paths n))

    chosen = Paths.realize x paths

    private
      commute : ∀ n → Square n (Paths.point x (fst chosen) n) (Paths.point x (fst chosen) (suc n))
      commute n = subst (λ p → Square n p (Paths.point x (fst chosen) (suc n)))
        (sym (snd chosen n))
        (subst (Square n (paths n)) (sym (snd chosen (suc n))) (snd (step n (paths n))))

      close : ∀ {z : Seq} (e : x ≡ z) (c : Edge z) →
              (∀ n → trans (a n) (Paths.point x e n) ≡
                     trans (cong (d n) (Paths.point x e (suc n))) (c n)) →
              subst Edge e a ≡ c
      close refl c h = Derived.funext R λ n → trans (sym (right (a n))) (h n)

    coherent : subst Edge (fst chosen) a ≡ b
    coherent = close (fst chosen) b commute
