{-# OPTIONS --safe --without-K #-}

-- Steps 2 and 3 of varying Glue. Use the actual contraction in
-- the internal equivalence to extend an assigned lift on ε, then
-- make the forward equation exact by backwards composition in B.
module Cartesian.GlueCorrection where

open import Foundation
open import Cartesian.Faces using (Dim; end; var)
open import Cartesian.Filling using (Box; Composition)
open import Cartesian.Decision using (Decide)
open import Cartesian.Pointed using (Pointed; basepoint; at-point; El)
open import Cartesian.PointedEquiv using (module Internal)
open import Cartesian.PointedComposition using (module Operations)
open import Cartesian.PointedGlue using (Univalence; module Row)
open Box
open Composition

-- A lift in an internal fibre includes an interior reading of its
-- path, not equality of the two local readings in the metatheory.
module Extension {V} (eq : Decide V) {i} {Z : Set i} (K : Z → Pointed i)
                 (N : Row.Normal V K) (z : Z) (b : fst (K z)) {E : Set}
                 (g : E → fst (fst N z)) (compatible : ∀ p q → g p ≡ g q) (ε : Dec E) where
  module R = Row V K using (B; project)
  H = fst N z
  f = R.project N z
  module T = Internal.Pair V (Z , (λ (_ : ⊤) → fst N)) R.B using (fibre)
  F = T.fibre (id , (λ _ → R.project N)) (z , (λ _ → b))
  mark = snd F tt (z , refl)
  module FC = Operations.Fixed eq mark using (hcom; free)
  Lift : Set i
  Lift = fst mark

  -- Both fields come from the given proof, not a newly chosen
  -- proof that the same map is an equivalence.
  witness = snd (snd N) z b
  centre : Lift
  centre = fst witness
  contraction : Lift → V → Lift
  contraction = snd witness (z , refl)
  assigned : E → Lift
  assigned p = g p , λ _ → f (g p)
  private
    line : Lift → Dim V → Lift
    line x (end false) = centre
    line x (end true) = x
    line x (var v) = contraction x v

    input : Box (λ (_ : Dim V) → Lift) E (end false)
    cap input = centre
    wall input t p = line (assigned p) t
    attach input p = refl
    agree input t p q = cong (λ a → line (a , λ _ → f a) t) (compatible p q)

  lift : Lift
  lift = compose (FC.hcom ε) input (end true)
  extends : ∀ p → lift ≡ assigned p
  extends p = on-wall (FC.hcom ε) input (end true) p
  free : ¬ E → fst lift ≡ basepoint H
  free n = cong fst (FC.free ε input (end true) n (λ ()))

  -- A path from f(t) to b, constant on the specified part.
  path : Dim V → fst (K z)
  path (end false) = f (fst lift)
  path (end true) = b
  path (var v) = snd lift v
  constant : (∀ p → f (g p) ≡ b) → ∀ t p → path t ≡ f (g p)
  constant hit (end false) p = cong (f ∘ fst) (extends p)
  constant hit (end true) p = sym (hit p)
  constant hit (var v) p = cong (λ l → snd l v) (extends p)

module Target {V} (eq : Decide V) {i} (u : Univalence i) {Z : Set i} (K : Z → Pointed i)
              (z : Z) {P E : Set} (side : P → Row.Clause V K) (ε : Dec E) (active : Dec (P ⊎ E)) where
  module R = Row V K using (project; Relative; module With)
  module D = R.With.Face u side using (select; insert; inspect; eta)
  module B = Operations.Fixed eq (K z) using (hcom; free)
  G : Dec P → Pointed i
  G α = fst (D.select α) z
  f : ∀ α → fst (G α) → fst (K z)
  f α = R.project (D.select α) z

  -- On a face insert the local point. Off the face use the
  -- corrected base. The intermediate type makes exactness explicit.
  finish : ∀ α b t → (P → f α t ≡ b) → R.Relative (D.select α) (z , b)
  finish (yes p) b t q = t , q p
  finish (no _) b t q = b , refl

  module Adjust (α : Dec P) (b : fst (K z)) (g : E → fst (G α))
                (coincide : ∀ p q → g p ≡ g q) (hit : ∀ p → f α (g p) ≡ b) where
    module X = Extension eq K (D.select α) z b g coincide ε using (path; lift; constant; extends; free)
    -- Backwards from 1 to 0. The two sides use the path and
    -- the projected prescribed value respectively.
    input : Box (λ (_ : Dim V) → fst (K z)) (P ⊎ E) (end true)
    cap input = b
    wall input j (inl p) = X.path j
    wall input j (inr q) = f α (g q)
    attach input (inl p) = refl
    attach input (inr q) = hit q
    agree input j (inl p) (inl q) = refl
    agree input j (inl p) (inr q) = X.constant hit j q
    agree input j (inr p) (inl q) = sym (X.constant hit j p)
    agree input j (inr p) (inr q) = cong (f α) (coincide p q)

    corrected : fst (K z)
    corrected = compose (B.hcom active) input (end false)
    exact : P → f α (fst X.lift) ≡ corrected
    exact p = sym (on-wall (B.hcom active) input (end false) (inl p))
    prescribed : ∀ p → corrected ≡ f α (g p)
    prescribed p = on-wall (B.hcom active) input (end false) (inr p)
    empty : ¬ P → ¬ E → b ≡ basepoint (K z) → corrected ≡ basepoint (K z)
    empty n m q = trans (B.free active input (end false)
      (λ { (inl p) → n p ; (inr e) → m e }) (λ ()))
      (trans (cong (Cartesian.Pointed.homogeneous (K z)) q) (at-point (K z)))

    aligned = finish α corrected (fst X.lift) exact
    partial = D.inspect α (z , corrected) aligned
    glued = D.insert α (z , corrected) partial
    eta : glued ≡ aligned
    eta = D.eta α (z , corrected) aligned

  open Adjust
  module Result (α : Dec P) (b : fst (K z)) (g : E → fst (G α))
                (q : ∀ p k → g p ≡ g k) (a : ∀ p → f α (g p) ≡ b) where
    module C = Adjust α b g q a using (glued; corrected; eta)
    answer = fst C.glued
    projects : f α answer ≡ C.corrected
    projects = snd C.glued

  on-side : ∀ α b g q a p → Result.answer α b g q a ≡ g p
  on-side (yes t) b g q a p = trans (cong fst (eta (yes t) b g q a)) (cong fst (X.extends (yes t) b g q a p))
  on-side (no n) b g q a p = trans (cong fst (eta (no n) b g q a)) (prescribed (no n) b g q a p)

  free : ∀ α b g q a → ¬ E → b ≡ basepoint (K z) → Result.answer α b g q a ≡ basepoint (G α)
  free (yes t) b g q a m e = trans (cong fst (eta (yes t) b g q a)) (X.free (yes t) b g q a m)
  free (no n) b g q a m e = trans (cong fst (eta (no n) b g q a)) (empty (no n) b g q a n m e)
