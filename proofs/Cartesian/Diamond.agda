{-# OPTIONS --safe --without-K #-}

-- Two independent specializations of actual Cartesian names.
-- The two length-two routes share their composite.
module Cartesian.Diamond where

open import Foundation
open import Cartesian.Faces using (Dim; end; var)
open import Cartesian.Uniform
open import Cartesian.Transition using (Phase; state; advance; _≤_; at-zero; change)
open import Cartesian.Container using (module SetRules; IsSet)
open import Cartesian.Bits using (bits-set)
open import Cartesian.Directed using (Chart; site; step; compose; identity; fresh-axis)
open import Cartesian.Matching hiding (El; apply; call)
open import Cartesian.MatchingArrow using (module Programs)
open import Cartesian.Silent using (module Everywhere)
open import Cartesian.FamilySpace using (module Space)
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules)

base-frame = layer empty ⊤
fork = layer base-frame Bool
square = layer fork ⊤

top bottom : Site square
top = inr tt
bottom = inl (inl (inr tt))

middle : Bool → Site square
middle b = inl (inr b)

private
  index : Bool → Bool → Site square
  index false false = top
  index true false = middle false
  index false true = middle true
  index true true = bottom

  monotone : ∀ a b c d → a ≤ c → b ≤ d → Hom square (index a b) (index c d)
  monotone false false false false _ _ = refl
  monotone false false false true _ _ = tt
  monotone false false true false _ _ = tt
  monotone false false true true _ _ = tt
  monotone false true _ false _ ()
  monotone false true false true _ _ = refl
  monotone false true true true _ _ = tt
  monotone true _ false _ ()
  monotone true false true false _ _ = refl
  monotone true false true true _ _ = tt
  monotone true true true false _ ()
  monotone true true true true _ _ = refl

  unique : Rules → (p q : Site square) → (f g : Hom square p q) → f ≡ g
  unique R (inl (inl (inr u))) (inl (inl (inr v))) = SetRules.prop R (λ _ _ → refl) {u} {v}
  unique R (inl (inl (inr u))) (inl (inr _)) ()
  unique R (inl (inr u)) (inl (inl _)) _ _ = refl
  unique R (inl (inr u)) (inl (inr v)) = bits-set
  unique R (inl _) (inr _) ()
  unique R (inr _) (inl _) _ _ = refl
  unique R (inr u) (inr v) = SetRules.prop R (λ _ _ → refl) {u} {v}

  flag : Bool → Phase Bool
  flag b = change (λ _ → var b) at-zero

chart : Rules → Chart (category square) Bool
site (chart R) w = index (state (flag false) w) (state (flag true) w)
step (chart R) {w} {v} f =
  monotone (state (flag false) w) (state (flag true) w) (state (flag false) v) (state (flag true) v)
           (advance (flag false) f) (advance (flag true) f)
identity (chart R) w = unique R (site (chart R) w) (site (chart R) w) _ _
compose (chart R) {w} {v} {z} f g = unique R (site (chart R) w) (site (chart R) z) _ _
fresh-axis (chart R) w s t = unique R (site (chart R) (fresh w)) (site (chart R) w) _ _

one : Bool → World Bool
one false = world Bool λ { false → end false ; true → var true }
one true = world Bool λ { false → var false ; true → end false }

both : World Bool
both = world Bool (λ _ → end false)

finish : ∀ b → one b ⇒ both
ren (finish b) _ = end false
base (finish false) false = refl
base (finish false) true = refl
base (finish true) false = refl
base (finish true) true = refl

-- These reductions check the actual chosen chart, including the
-- intermediate sites, independently of the naturality of a filler.
through : (R : Rules) (b : Bool) → site (chart R) (one b) ≡ middle b
through R false = refl
through R true = refl

same-restriction : ∀ R → step (chart R) (chain (to (one false)) (finish false)) ≡
                         step (chart R) (chain (to (one true)) (finish true))
same-restriction R = refl

-- Both old arguments project to false on both sides. On either
-- side the input true exists and has no preimage at the top.
private
  tip-args : Obj base-frame lzero
  tip-args = only , λ _ _ → ⊤

  sides : Obj fork lzero
  sides = tip-args , λ _ _ → Bool

A : Obj square lzero
A = sides , λ _ x → (∀ b → snd x b ≡ false) × Bool

old : Bool → AtSite square A top
old b = ((only , (λ _ → tt)) , (λ _ → false)) , (λ _ → refl) , b

missing : ∀ b x → ¬ (snd (project square A top (middle b) tt x) ≡ true)
missing b (x , h , _) q = impossible (trans (sym (h b)) q)
  where
    impossible : false ≡ true → ⊥
    impossible ()

collapse : ∀ b → project square A top (middle b) tt (old false) ≡
                 project square A top (middle b) tt (old true)
collapse b = refl

-- The common result is a small type. Each side gives a path
-- to the type selected by its local argument. The last datum
-- compares these paths after the TWO argument corrections.
selected : Bool → Set
selected false = Bool
selected true = ⊤

private
  level = lsuc lzero
  tip : Over base-frame tip-args level
  tip = only , λ _ _ _ _ → Set

  paths : Over fork sides level
  paths = tip , λ _ _ b y → snd y tt ≡ selected b

D : Over square A (lsuc lzero)
D = paths , λ _ x a y →
    trans (snd y false) (cong selected (fst a false)) ≡
    trans (snd y true) (cong selected (fst a true))

FillTop : (Bool ≡ Bool) → (Bool ≡ Bool) → Set₁
FillTop p q = snd D tt (fst (old false)) (snd (old false))
  ((only , (λ _ → Bool)) , (λ { false → p ; true → q }))

same-path : ∀ p → FillTop p p
same-path p = refl

detect : ∀ p → FillTop refl p → refl ≡ p
detect p h = trans h (right-unit p)
  where
    right-unit : ∀ {X Y : Set} (r : X ≡ Y) → trans r refl ≡ r
    right-unit refl = refl

-- Compare actual programs at the bottom, for an arbitrary varying
-- domain and result. The caller supplies the bottom argument directly.
module Compare (R : Rules) (S : Signature) (commands : IsSet (Command S))
               {k} (I : Set k) (ends : Bool → I) (shrink : ∀ s → ends false ≡ s)
               (C : Frame) (J : Chart (category C) Bool)
               {i} (X : Space.Context R I ends shrink Bool → Obj C i)
               (j : Level) (Y : ∀ θ → Over C (X θ) j) where
  open Programs.Lines.For R S commands C I ends shrink J X j Y using (object; whole; call; module Domain)
  module Test {r φ} (b : Tube object r φ) (t : Bool) where
    private
      filled = fill (whole b)
    route : Bool → El object both (end t)
    route a = res object (finish a) {end t} refl
                (res object (to (one a)) {end t} refl (filled generic (end t)))

    agrees : ∀ a → route a ≡ filled both (end t)
    agrees a = trans
      (cong (res object (finish a) {end t} refl) (natural (whole b) (to (one a)) {end t} refl))
      (natural (whole b) (finish a) {end t} refl)

    programs : ∀ (x : El Domain.object both (end t)) p →
      call both (end t) (route false) x p ≡ call both (end t) (route true) x p
    programs x p = cong (λ g → call both (end t) g x p) (trans (agrees false) (sym (agrees true)))

-- At the same middle site, false and true require the *same*
-- lower output to be both Bool and Unit. Each argument separately
-- has a result. There is no global pure function choosing them.
no-pure : ¬ G square (Pi square A (lsuc lzero) D)
no-pure ((low , h) , _) = absurd (subst subsingleton eq (λ _ _ → refl) false true)
  where
    subsingleton : Set → Set
    subsingleton Y = ∀ a b → _≡_ {A = Y} a b
    x : G base-frame tip-args
    x = only , λ _ → tt
    eq : ⊤ ≡ Bool
    eq = trans (sym (h false x true)) (h false x false)
    absurd : false ≡ true → ⊥
    absurd ()

module Separation (R : Rules) (S : Signature) (commands : IsSet (Command S)) where
  open Programs R S commands using (arrow)
  open Everywhere R S commands using (build; module Witness)

  protected-section : G square (arrow square A (lsuc lzero) D)
  protected-section = Witness.function (build square A (lsuc lzero) D)

  no-elimination : ¬ (G square (arrow square A (lsuc lzero) D) → G square (Pi square A (lsuc lzero) D))
  no-elimination force = no-pure (force protected-section)
