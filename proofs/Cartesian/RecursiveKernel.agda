{-# OPTIONS --safe --without-K --two-level #-}

-- Compile the two clauses of the observed recursion using the existing
-- list eliminator. The induction hypothesis is the result for the tail.
module Cartesian.RecursiveKernel where

open import Foundation hiding (List; cast)
open import Cartesian.Expression using (Code; ref; _∙_; int; list; local; types; hit; choice; codes; module Small; module Context)
open import Cartesian.RecursiveList using (Spine; encode)
open import Cartesian.Decision using (decided)
import Cartesian.CallLocals as Locals
import Cartesian.ImplicitLists as L
import Cartesian.RecursiveList as R
import Data.Matrix as Matrix
import Data.Decision as Check
import Data.CheckClosure as CC
import Syntax as K
import Model as M
import Data.Induction as D

module Kernel where
  open K hiding (refl; suc; zero)

  lists : (σ : Sub Δ Γ) → List Int [ σ ] ≈ List Int
  lists σ = chain (sub-List σ) (List-cong (sub-Int σ))

  private
    step : Tm (Γ ▻ List Int ▻ Int [ wk ] ▻ List Int [ wk ]) (List Int)
    step = item
      (cast (chain (under (chain (under (sub-Int wk) wk) (sub-Int wk)) wk) (sub-Int wk))
        (top ⟨ wk ⟩))
      (cast (chain (under (lists wk) wk) (lists wk)) top)

  rebuild : Tm Γ (List Int) → Tm Γ (List Int)
  rebuild xs = cast (lists (single xs)) (list-induction (List Int)
    (cast (rev (lists _)) nil) (cast (rev (lists _)) step) xs)

  computes : (xs : Tm Γ (List Int)) (ρ : M.Env Γ) →
    M.sound (rebuild xs) ρ ≡ M.sound xs ρ
  computes {Γ = Γ} xs ρ = go (M.sound xs ρ)
    where
    go : (ys : Foundation.List (M.interpret (Int {Γ = Γ}) ρ)) →
      D.list-elim (λ _ → M.interpret (List Int) ρ) []
        (λ x _ ih → x ∷ ih) ys ≡ ys
    go [] = refl
    go (i ∷ is) = cong (i ∷_) (go is)

  commutes : (xs : Tm Γ (List Int)) (σ : Sub Δ Γ) (ρ : M.Env Δ) →
    M.sound (rebuild xs ⟨ σ ⟩) ρ ≡ M.sound (rebuild (cast (lists σ) (xs ⟨ σ ⟩))) ρ
  commutes xs σ ρ = trans (computes xs (M.substitute σ ρ))
    (sym (computes (cast (lists σ) (xs ⟨ σ ⟩)) ρ))

private
  decode : Code → Spine
  decode (_ ∙ ref (suc (suc (suc (suc (suc i))))) ∙ tail) = i ∷ decode tail
  decode _ = []

  retract : ∀ xs → decode (encode xs) ≡ xs
  retract [] = refl
  retract (i ∷ xs) = cong (i ∷_) (retract xs)

  recover : ∀ {xs ys} → encode xs ≡ encode ys → xs ≡ ys
  recover {xs} {ys} eq = trans (sym (retract xs)) (trans (cong decode eq) (retract ys))

-- Check the original caller using the usual source classifier. In
-- particular a position outside the caller cannot be a list element.
context : ℕ → Foundation.List Code
context zero = []
context (suc n) = int ∷ context n

typed : ∀ Γ n → Context.Typed Γ (context n)
typed Γ zero = tt
typed Γ (suc n) = inr (inl refl) , typed (Γ ++ int ∷ []) n

module Caller (n : ℕ) where
  Γ = context n
  Δ = K.block K.ε (Locals.Caller.points Γ) (λ _ → K.Int)

  get : ∀ i → hit int ≡ types Γ (local i) → K.Tm Δ K.Int
  get i h = K.cast (K.sub-Int K.drop-block)
    (K.slot (Locals.Keys.point int (local i) (refl , h)))

  Valid : Spine → Set
  Valid xs = hit (list ∙ int) ≡ types Γ (encode xs)

  term : ∀ xs → ⦃ _ : L.Spine xs ⦄ → (p : Valid xs) → K.Tm Δ (K.List K.Int)
  term .[] ⦃ L.stop ⦄ _ = K.nil
  term .(i ∷ xs) ⦃ L.step {i} {xs} ⦃ shape ⦄ ⦄ p = K.item
    (get i (snd (fst (Small.elements Γ int int (local i) (encode xs) p))))
    (term xs ⦃ shape ⦄ (snd (snd (Small.elements Γ int int (local i) (encode xs) p))))

  private
    -- Eliminate the list in Set only when computing its denotation.
    -- The strict layout used for kernel syntax carries no values.
    values : ∀ xs → (p : Valid xs) → (ρ : M.Env Δ) → Foundation.List (M.interpret (K.Int {Γ = Δ}) ρ)
    values [] _ ρ = []
    values (i ∷ xs) p ρ = M.sound
      (get i (snd (fst (Small.elements Γ int int (local i) (encode xs) p)))) ρ ∷
      values xs (snd (snd (Small.elements Γ int int (local i) (encode xs) p))) ρ

    sound : ∀ {xs} (a : L.Spine xs) (p : Valid xs) (ρ : M.Env Δ) →
      M.sound (term xs ⦃ a ⦄ p) ρ ≡ values xs p ρ
    sound L.stop p ρ = refl
    sound (L.step {i} {xs} ⦃ a ⦄) p ρ =
      let ih , tail = Small.elements Γ int int (local i) (encode xs) p
      in cong (M.sound (get i (snd ih)) ρ ∷_) (sound a (snd tail) ρ)

    agree : ∀ ρ {xs ys} (p : Valid xs) (q : Valid ys) → xs ≡ ys → values xs p ρ ≡ values ys q ρ
    agree ρ {xs} p q refl = cong (λ h → values xs h ρ) (decided (choice codes) p q)

    congruent : ∀ {xs ys} ⦃ a : L.Spine xs ⦄ ⦃ b : L.Spine ys ⦄ (p : Valid xs) (q : Valid ys) → xs ≡ ys →
      ∀ {l} {Ω : K.Ctx l} (σ : K.Sub Ω Δ) (ρ : M.Env Ω) →
      M.sound (K._⟨_⟩ (term xs p) σ) ρ ≡ M.sound (K._⟨_⟩ (term ys q) σ) ρ
    congruent ⦃ a ⦄ ⦃ b ⦄ p q eq σ ρ =
      let γ = M.substitute σ ρ
      in trans (sound a p γ) (trans (agree γ p q eq) (sym (sound b q γ)))

  module Verified (xs ys zs : Spine)
      ⦃ sx : L.Spine xs ⦄ ⦃ sy : L.Spine ys ⦄ ⦃ sz : L.Spine zs ⦄
      (px : Valid xs) (py : Valid ys) (pz : Valid zs)
      (e : (encode xs ≡ encode ys) × (encode ys ≡ encode zs)) where
    application = Kernel.rebuild (term xs px)
    goal = K.Id application (term ys py)
    witness = K.refl (term zs pz)
    commutes : ∀ {l} {Ω : K.Ctx l} (σ : K.Sub Ω Δ) (ρ : M.Env Ω) →
      M.sound (K._⟨_⟩ application σ) ρ ≡
      M.sound (Kernel.rebuild (K.cast (Kernel.lists σ) (K._⟨_⟩ (term xs px) σ))) ρ
    commutes σ = Kernel.commutes (term xs px) σ

    -- Reinterpret the *actual* witness after any kernel substitution,
    -- including one identifying previously distinct positions.
    proof : ∀ {l} {Ω : K.Ctx l} (σ : K.Sub Ω Δ) (ρ : M.Env Ω) →
      M.interpret (K._[_] goal σ) ρ
    proof σ ρ = trans (Kernel.computes (term xs px) (M.substitute σ ρ))
      (trans (congruent {xs} {zs} px pz (recover {xs} {zs} (trans (fst e) (snd e))) σ ρ)
      (trans (M.sound (K._⟨_⟩ witness σ) ρ)
        (sym (congruent {ys} {zs} py pz (recover {ys} {zs} (snd e)) σ ρ))))

-- One set of spines feeds the termination proof, conversion checker,
-- source typing and kernel interpretation. No second quotation.
module Observed (g : Matrix.Grade) (ok : Check.accepts (CC.Verify.verify (R.edge g)) ≡ true)
    (n : ℕ) (xs ys zs : Spine)
    ⦃ sx : L.Spine xs ⦄ ⦃ sy : L.Spine ys ⦄ ⦃ sz : L.Spine zs ⦄
    (px : Caller.Valid n xs) (py : Caller.Valid n ys) (pz : Caller.Valid n zs) where
  open R.Observed g ok xs ys zs public
  scope = typed [] n
  module Realize (e : Claim) = Caller.Verified n xs ys zs px py pz e

private
  module Sample = Observed Matrix.strong refl 2 (1 ∷ 0 ∷ []) (1 ∷ 0 ∷ []) (1 ∷ 0 ∷ []) refl refl refl
  module Checked = Sample.Realize (Sample.verify 1 refl refl) using (proof; commutes)
  invalid : ¬ Caller.Valid 2 (2 ∷ [])
  invalid ()
