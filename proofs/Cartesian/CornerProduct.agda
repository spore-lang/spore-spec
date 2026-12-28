{-# OPTIONS --safe --without-K #-}

-- In the original square the argument has Kan and the result
-- has scoped filling. Nevertheless the two internal products
-- below do not admit a filler for every raw, pairwise Tube.
module Cartesian.CornerProduct where

open import Foundation
open import Cartesian.Faces using (Dim; end; var; act-dim; _·_)
open import Cartesian.Uniform
open import Cartesian.Context using (Transport; module Over)
open import Cartesian.Dependent using (Fib; push; Arrow; Boundary; face; lower; sides; module Reindex)
open import Cartesian.Kripke using (Solution; initial; lateral; op; run; runs)
open import Cartesian.Filling using (Box)
open import Cartesian.ProbeFamily using (module Fibre)
open Box
open import Cartesian.Presentation using (Map; at; carries; tube; Equivalent; module From)
open import Cartesian.Palette using (colours; Query; snap; boundary; module Example)
open import Cartesian.Corners using (eq; domain; data-at; Token; Allowed; Closed; Env; module Proof)
open import Cartesian.ProbeTypes using (Code; family; pi; module Model)
open import Cartesian.ProbeArrow using (module Interpretation)
open import Cartesian.Leaves using (module Control)
open import Cartesian.ProgramKan using (module Theorem)
open import Cartesian.Container using (IsSet)
open import PathRules using (Rules; module Derived)
open import Task.Tree using (Signature; Command)

module Test (R : Rules) (twist : Bool ≡ Bool) (flips : cast twist true ≡ false) where
  open Derived R using (funext)
  open Model R eq using (module Realize; at-probe; sub-probe)
  open Example R twist flips using (module Detect; predicate; disjoint; input)

  private
    endpoint : ∀ {X} (ρ : X → Dim ⊤) d → Closed (act-dim (snap ρ) d)
    endpoint ρ (end _) = tt
    endpoint ρ (var x) with ρ x
    ... | end _ = tt
    ... | var _ = tt

    corner : ∀ w (ρ : Query w) → Allowed (at-probe w (snap ρ)) true
    corner w ρ x = endpoint ρ (env w x)

    unique-corner : ∀ α (a b : Allowed α true) → a ≡ b
    unique-corner α a b = funext λ x → unique (α x) (a x) (b x)
      where
        unique : ∀ d (x y : Closed d) → x ≡ y
        unique (end _) x y = refl
        unique (var _) ()

    commute : ∀ {X Y : Set} (ρ : Y → Dim ⊤) (σ : X → Dim Y) → snap (ρ · σ) ≡ snap ρ · σ
    commute ρ σ = funext λ x → by (σ x)
      where
        by : ∀ d → snap (λ (_ : ⊤) → act-dim ρ d) tt ≡ act-dim (snap ρ) d
        by (end _) = refl
        by (var _) = refl

  -- Observe only the second input, and only at closed probes.
  -- The other probes need not admit the argument. No extraction
  -- from an arbitrary program is involved.
  module Observe (W : Set₁) (V : Bool → W → Set₁) (put : Set → W)
      (mark : ∀ Y x → ⊤ ⊎ Y → V x (put Y))
      (distinct : ¬ (mark Bool true (inr false) ≡ mark Bool true (inr true))) where
    F : family domain (lsuc lzero)
    F = (λ _ → W) , λ α x h → V x
    code = pi domain F
    P = Realize.object code
    module TestMap = Detect put (V true) (λ Y → mark Y true) distinct

    private
      Row : Env → (Bool → W) → Set₁
      Row = snd code

      constant : ∀ {α β} (p : α ≡ β) Y z →
        subst (λ γ → Row γ (λ _ → put Y)) p (λ x _ → mark Y x z) ≡ (λ x _ → mark Y x z)
      constant refl Y z = refl

      view : ∀ {α β} (p : α ≡ β) g (h : Row α g) a b →
        h true a ≡ subst (λ γ → Row γ g) p h true b
      view {α} refl g h a b = cong (h true) (unique-corner α a b)

    write : Map colours P
    at write w t (Y , h) = (λ _ → put Y) , λ ρ x _ → mark Y x (h ρ)
    carries write f e (Y , h) = cong ((λ _ → put Y) ,_)
      (funext λ ρ → constant (sub-probe f ρ) Y (h (ρ · ren f)))

    read : Map P TestMap.target
    at read w t (g , h) = g true , λ ρ → h (snap ρ) true (corner w ρ)
    carries read {w} {v} f e (g , h) = cong (g true ,_) (funext λ ρ →
      via (ρ · ren f) ρ (commute ρ (ren f)))
      where
        via : ∀ σ ρ → snap σ ≡ snap ρ · ren f →
          h (snap σ) true (corner w σ) ≡
          subst (λ γ → Row γ g) (sub-probe f (snap ρ)) (h (snap ρ · ren f)) true (corner v ρ)
        via σ ρ q = compare (snap σ) (corner w σ) q
          where
            compare : ∀ τ a → τ ≡ snap ρ · ren f →
              h τ true a ≡ subst (λ γ → Row γ g) (sub-probe f (snap ρ)) (h (snap ρ · ren f)) true (corner v ρ)
            compare _ a refl = view (sub-probe f (snap ρ)) g _ a _

    module Bad = TestMap.TestMap write read (λ w t Y g → refl)
    box-of-functions = tube write input
    impossible : ¬ Filler box-of-functions
    impossible = Bad.refute
    no-kan : ¬ Kan P
    no-kan = Bad.no-fill

  module Pure = Observe Set (λ x Y → Token x → Y → Set) id
    (λ Y x z _ → predicate Y z) (λ p → disjoint (cong (λ g → g tt) p))

  no-pi : ¬ Kan (Realize.object (pi domain data-at))
  no-pi = Pure.no-kan

  module Protected (S : Signature) (commands : IsSet (Command S)) where
    open Control R S commands using (TreeOf; Leaf)
    open Theorem R S commands using (returned; leaf)
    open Interpretation R S commands using (arrow)
    module Runtime = Observe (TreeOf Set)
      (λ x z → (l : Leaf (fst z)) → Token x → snd z l → Set)
      (λ Y → returned , λ _ → Y)
      (λ Y x z _ _ → predicate Y z)
      (λ p → disjoint (cong (λ g → g leaf tt) p))

    object = Realize.object (arrow domain data-at)
    no-arrow : ¬ Kan object
    no-arrow = Runtime.no-kan

    no-equivalent : ∀ {i} {L : Line Bool i} → Equivalent object L → ¬ Kan L
    no-equivalent e k = no-arrow (From.transfer e k)

  -- Fix the two old names at one corner, retaining two independent
  -- ambient names for a *new* box. The old scoped hypothesis cannot
  -- simply be applied here. In fact no transport can make it true.
  module Specialize where
    open Proof R using (A; B; module D)
    δ : Bool → Dim Bool
    δ _ = end false
    A′ = reindex δ A
    B′ = Reindex.restricted B δ

    private
      apply-colour : ∀ w t → El colours w t → Arrow B′ w t
      apply-colour w t z = D.call (pull δ w) t (at Pure.write (pull δ w) t z)

      stable : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u) {x y}
        (p : res A′ f {t} e x ≡ y) {z s} → res colours f {t} e z ≡ s →
        push B′ f {t} e {x} p (apply-colour w t z x) ≡ apply-colour v u s y
      stable {w} {v} f {t} {u} e {x} {y} p {z} refl =
        trans (D.natural-call (pull-map δ f) {t} e (at Pure.write (pull δ w) t z) {x} p)
          (cong (λ g → D.call (pull δ v) u g y) (carries Pure.write (pull-map δ f) {t} e z))

    problem : Boundary B′ (end false) boundary
    cap (face problem w) = apply-colour w (end false) (cap (box input w))
    wall (face problem w) t p = apply-colour w t (wall (box input w) t p)
    attach (face problem w) p = cong (apply-colour w (end false)) (attach (box input w) p)
    agree (face problem w) t p q = cong (apply-colour w t) (agree (box input w) t p q)
    lower problem f {x} p = stable f {end false} refl {x} p (base-res input f)
    sides problem f {t} e {x} p h k = stable f {t} e {x} p (wall-res input f {t} e h k)

    private
      x : ∀ w t → El A′ w t
      x w t = true , λ _ _ → tt

      step : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u) →
             res A′ f {t} e (x w t) ≡ x v u
      step {w} {v} f {t} e = cong (true ,_) (funext λ ρ →
        unique-corner (at-probe (pull δ v) ρ) (snd (res A′ f {t} e (x w t)) ρ) (λ _ → tt))

      module Seen = Pure.TestMap
      reading : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u)
        (z : Fib B′ w t (x w t)) → res Seen.target f {t} e z ≡
        push B′ f {t} e {x w t} (step f {t} e) z
      reading {w} {v} f {t} {u} e (Y , g) = compare _ (funext λ ρ →
        unique-corner (at-probe (pull δ v) ρ) (snd (res A′ f {t} e (x w t)) ρ) (λ _ → tt))
        where
          part : ∀ {α β} (p : α ≡ β) a h → h ≡ Fibre.send domain data-at true Y p a h
          part refl a h = refl
          compare : ∀ h (q : snd (res A′ f {t} e (x w t)) ≡ h) →
            res Seen.target f {t} e (Y , g) ≡ push B′ f {t} e {x w t} {true , h} (cong (true ,_) q) (Y , g)
          compare _ refl = cong (Y ,_) (funext λ ρ →
            part (sub-probe (pull-map δ f) ρ) (λ _ → tt) (g (ρ · ren f)))

    impossible : ¬ Solution problem
    impossible s = Seen.Obstruction.impossible answer
      where
        answer : Filler (tube Seen.tag input)
        fill answer w t = run (op s) w t (x w t)
        same answer w = initial s w (x w (end false))
        on-wall answer w t p = lateral s w t p (x w t)
        natural answer {w} f {t} e = trans (reading f {t} e (fill answer w t))
          (runs (op s) f {t} e {x w t} (step f {t} e))

    no-scoped : ∀ (D′ : Transport A′) → ¬ Over.Filling D′ B′
    no-scoped D′ K = impossible (Over.Solve.solution D′ K problem)
