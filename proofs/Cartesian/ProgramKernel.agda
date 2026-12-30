{-# OPTIONS --safe --without-K --two-level #-}

-- Realize the data produced by an open program in the existing kernel
-- caller. This translation also covers Int literals and nested data.
-- It never chooses a denotation for an unapplied closure.
module Cartesian.ProgramKernel where

open import Foundation
open import Agda.Primitive using (SSet)
open import Data.Dickson using (Fin)
open import Arithmetic.Natural using (_<_; _≤_; rise; ≤-refl; ≤-trans; unrise; below-sum; +-suc)
open import Evidence.Decision using (Witness; extract)
open import Inference.Program.Syntax
open import Inference.Program.Patterns using (free)
open import Inference.Program.Flow using (Table)
import Inference.Program.Replay as Replay
import Inference.Program.Machine as Machine
import Inference.Program.Match as Match
import Inference.Program.Execution as Execution
import Inference.Program.Rank as Rel
import Inference.Program.Typing as T
import Inference.Program.Conversion as Conversion
import Inference.Program.Forwarding as F
import Inference.Program.Decision as Decision
import Inference.Program.Substitution as Sub
open import Cartesian.ProgramData
import Cartesian.RecursiveKernel as R
import Cartesian.Expression as X
open import Cartesian.Decision using (decided)
import Model as M
import Syntax as K

module Data {m : ℕ} (n : ℕ) where
  open Language (Fin m)
  open R.Caller n using (Γ; Δ; get)

  -- Use the very same typed Int slots as the dependent call replay.
  private
    present : ∀ i → Dec (hit X.int ≡ X.types Γ (X.local i))
    present i = X.choice X.codes (hit X.int) (X.types Γ (X.local i))

  assign : M.Env Δ → ℕ → Value
  assign ρ i with present i
  ... | yes p = lit (M.sound (get i p) ρ)
  ... | no _ = neutral i

  open Values {m} Δ public

  private
    variable
      a b : Ty
      A : Layout a
      B : Layout b
      v w : Value

  data Quote : ∀ {a} → Layout a → Value → SSet where
    instance
      at-slot : ∀ {i} → Quote ints (neutral i)
      numeral : ∀ {i} → Quote ints (lit i)
      truth : ∀ {b} → Quote bits (flag b)
      trivial : Quote units one
      empty′ : Quote (lists ⦃ A ⦄) none
      cell′ : ⦃ _ : Quote A v ⦄ → ⦃ _ : Quote (lists ⦃ A ⦄) w ⦄ → Quote (lists ⦃ A ⦄) (pack item v w)
      pair′ : ⦃ _ : Quote A v ⦄ → ⦃ _ : Quote B w ⦄ → Quote (pairs ⦃ A ⦄ ⦃ B ⦄) (pack tuple v w)
      first′ : ⦃ _ : Quote A v ⦄ → Quote (sums ⦃ A ⦄ ⦃ B ⦄) (wrap left v)
      second′ : ⦃ _ : Quote B v ⦄ → Quote (sums ⦃ A ⦄ ⦃ B ⦄) (wrap right v)

  -- Membership in the caller context is checked at every neutral.
  Valid : Quote A v → Set
  Valid (at-slot {i}) = hit X.int ≡ X.types Γ (X.local i)
  Valid (cell′ ⦃ p ⦄ ⦃ q ⦄) = Valid p × Valid q
  Valid (pair′ ⦃ p ⦄ ⦃ q ⦄) = Valid p × Valid q
  Valid (first′ ⦃ p ⦄) = Valid p
  Valid (second′ ⦃ q ⦄) = Valid q
  Valid _ = ⊤

  private
    _>>=_ = then-match
    both : ∀ {X Y : Set} → Choice X → Choice Y → Choice (X × Y)
    both l r = do
      x ← l
      y ← r
      hit (x , y)

  check′ : ∀ (q : Quote A v) → Choice (Valid q)
  check′ (at-slot {i}) with present i
  ... | yes p = hit p
  ... | no _ = miss
  check′ (cell′ ⦃ p ⦄ ⦃ q ⦄) = both (check′ p) (check′ q)
  check′ (pair′ ⦃ p ⦄ ⦃ q ⦄) = both (check′ p) (check′ q)
  check′ (first′ ⦃ p ⦄) = check′ p
  check′ (second′ ⦃ q ⦄) = check′ q
  check′ numeral = hit tt
  check′ truth = hit tt
  check′ trivial = hit tt
  check′ empty′ = hit tt

  term : ∀ (q : Quote A v) → Valid q → K.Tm Δ (ty A)
  term (at-slot {i}) p = get i p
  term (numeral {i}) _ = K.integer i
  term (truth {b}) _ = K.bit b
  term trivial _ = K.unit
  term empty′ _ = K.nil
  term (cell′ ⦃ p ⦄ ⦃ q ⦄) h = K.item (term p (fst h)) (term q (snd h))
  term {A = pairs ⦃ _ ⦄ ⦃ B ⦄} (pair′ ⦃ p ⦄ ⦃ q ⦄) h =
    K.pair (term p (fst h)) (K.cast (K.rev (K.cancel (term p (fst h)) (ty B))) (term q (snd h)))
  term (first′ ⦃ p ⦄) h = K.left (term p h)
  term (second′ ⦃ q ⦄) h = K.right (term q h)

  sound : ∀ (q : Quote A v) (p : Valid q) ρ →
    encode A ρ (M.sound (term q p) ρ) ≡ Match.Change.val (Fin m) (assign ρ) v
  sound (at-slot {i}) p ρ with present i
  ... | no bad = abort (bad p)
  ... | yes h = cong (λ e → lit (M.sound (get i e) ρ)) (decided (X.choice X.codes) p h)
  sound numeral _ _ = refl
  sound truth _ _ = refl
  sound trivial _ _ = refl
  sound empty′ _ _ = refl
  sound (cell′ ⦃ x ⦄ ⦃ xs ⦄) h ρ = cong₂ (pack item) (sound x (fst h) ρ) (sound xs (snd h) ρ)
  sound (pair′ ⦃ x ⦄ ⦃ y ⦄) h ρ = cong₂ (pack tuple) (sound x (fst h) ρ) (sound y (snd h) ρ)
  sound (first′ ⦃ x ⦄) h ρ = cong (wrap left) (sound x h ρ)
  sound (second′ ⦃ y ⦄) h ρ = cong (wrap right) (sound y h ρ)

  agree : ∀ (x : Quote A v) (y : Quote A w) (p : Valid x) (q : Valid y) ρ → v ≡ w →
    M.sound (term x p) ρ ≡ M.sound (term y q) ρ
  agree {A = A} x y p q ρ refl =
    faithful A ρ (trans (sound x p ρ) (sym (sound y q ρ)))

private
  integers : ℕ → List Ty
  integers zero = []
  integers (suc n) = int ∷ integers n

-- The endpoint terms are computed by the actual program. Quotation
-- only reifies their returned data. The runs below relate those terms
-- to the original syntax, including every delayed application.
module Verified {m : ℕ} (D : Language.Program (Fin m)) (direct : Table m)
  (q : Replay.Query m) (e : Replay.Review.Evidence m D direct q)
  (claim : Replay.Review.Claim m D direct q)
  (n : ℕ) (slots : Replay.Query.types q ≡ integers n) where
  open Language (Fin m)
  open Replay.Query q using (carrier; left-end; right-end; witness; Γ; ρ)
  open Replay.Review m D direct q using (lhs; rhs; refl-argument; start; typed)
  open Machine D using (_↝_; _▷_; return; run; unique; complete)
  open Rel D using (Related; Envs; scalar; extend; nil′; yield; base)
  open T D direct using (Has)
  module Total = Replay.Review.AtInputs.Evidence.Total e
  open Execution D using (value; path; output; Run)
  open Conversion D using (module Endpoints)
  open Decision D direct using (Ground)
  open Data {m} n
  open R.Caller n using (Δ)

  private
    ground : ∀ {a} → Layout a → Ground a
    ground ints = tt
    ground bits = tt
    ground units = tt
    ground (lists ⦃ a ⦄) = ground a
    ground (pairs ⦃ a ⦄ ⦃ b ⦄) = ground a , ground b
    ground (sums ⦃ a ⦄ ⦃ b ⦄) = ground a , ground b

    l = lhs e
    r = rhs e
    z = refl-argument e

    -- All the original arguments are assigned. Neutral fallback in
    -- assign is unreachable at a well-scoped position.
    located : ∀ k i → i < k → hit X.int ≡ X.types (R.context k) (X.local i)
    located (suc k) zero _ = refl
    located (suc k) (suc i) p = located k i (unrise p)

    arguments : ∀ γ i k → i + k ≤ n →
      let us = integers k
          env = Sub.env D (assign γ) (Replay.locals m i us)
      in Envs base (map (λ a → a , free) us) env env
    arguments γ i zero _ = nil′
    arguments γ i (suc k) p with X.choice X.codes (hit X.int) (X.types (R.context n) (X.local i))
    ... | no bad = abort (bad (located n i (≤-trans (rise (below-sum i k)) bound)))
      where bound = subst (_≤ n) (+-suc i k) p
    ... | yes h = extend (scalar _) tt (arguments γ (suc i) k (subst (_≤ n) (+-suc i k) p))

    inputs : ∀ γ → Envs base Γ (Sub.env D (assign γ) ρ) (Sub.env D (assign γ) ρ)
    inputs γ = subst (λ us → let env = Sub.env D (assign γ) (Replay.locals m 0 us)
                             in Envs base (map (λ a → a , free) us) env env)
                     (sym slots) (arguments γ 0 n (≤-refl n))

  module Realize ⦃ A : Layout carrier ⦄
    ⦃ x : Quote A (value l) ⦄ ⦃ y : Quote A (value r) ⦄ ⦃ w : Quote A (value z) ⦄
    (px : Witness (check′ x)) (py : Witness (check′ y)) (pw : Witness (check′ w)) where

    private
      xv = extract (check′ x) px
      yv = extract (check′ y) py
      wv = extract (check′ w) pw

    goal = K.Id (term x xv) (term y yv)
    proof-term = K.refl (term w wv)

    proof : ∀ {g} {Ω : K.Ctx g} (σ : K.Sub Ω Δ) (ρ : M.Env Ω) →
      M.interpret (K._[_] goal σ) ρ
    proof σ ρ = let γ = M.substitute σ ρ in
      trans (agree x w xv wv γ
        (Endpoints.reflects (path l) (path z) (snd (output l)) (snd (output z)) (fst claim)))
      (trans (M.sound (K._⟨_⟩ proof-term σ) ρ)
        (sym (agree y w yv wv γ
          (Endpoints.reflects (path r) (path z) (snd (output r)) (snd (output z)) (snd claim)))))

    module Natural {g} {Ω : K.Ctx g} (σ : K.Sub Ω Δ) (ρ : M.Env Ω) where
      γ = M.substitute σ ρ
      module S = Sub D (assign γ)

      Computes : Term → K.Tm Δ (ty A) → Set
      Computes t a = S.act (start t) ↝ (return (encode A γ (M.sound (K._⟨_⟩ a σ) ρ)) ▷ [])

      private
        commute : ∀ {t} (a : Run (start t)) (p : Quote A (value a)) (h : Valid p) →
          Computes t (term p h)
        commute {t} a p h = subst (λ v → S.act (start t) ↝ (return v ▷ []))
          (sym (sound p h γ)) (S.steps (path a))

      Fields : (Term → Term) → Set
      Fields f = Computes (f left-end) (term x xv) × Computes (f right-end) (term y yv) ×
        Computes (f witness) (term w wv)

      commutes : Fields id
      commutes = commute l x xv , commute r y yv , commute z w wv

      -- Reconcile the typed normalization theorem on the substituted
      -- inputs with the substituted open run by determinism.
      private
        typed-run : ∀ {t} → Has miss Γ t carrier → ∀ {v} →
          S.act (start t) ↝ (return v ▷ []) → Related carrier v v
        typed-run h p with Total.evaluate h (inputs γ)
        ... | yield a b f g r = subst (Related carrier _) (unique (complete g) p)
          (subst (λ x → Related carrier x b) (unique (complete f) p) r)

      Checked : K.Tm Δ (ty A) → Set
      Checked t = let v = encode A γ (M.sound (K._⟨_⟩ t σ) ρ) in Related carrier v v

      preserves : Checked (term x xv) × Checked (term y yv) × Checked (term w wv)
      preserves = let _ , _ , hl , hr , hz = typed e
                      cl , cr , cz = commutes
                  in typed-run hl cl , typed-run hr cr , typed-run hz cz

    -- Reuse the three original kernel terms at every substitution.
    -- Only the source computations have been redirected.
    module Redirect (π : F.Action D) (ok : F.Image.Implements D π) where
      module Transfer = Total.Companion π ok

      commutes : ∀ {g} {Ω : K.Ctx g} (σ : K.Sub Ω Δ) (δ : M.Env Ω) →
        Natural.Fields σ δ (F.Image.term D π)
      commutes σ δ = let _ , _ , hl , hr , hz = typed e
                         cl , cr , cz = Natural.commutes σ δ
                         env = inputs (M.substitute σ δ)
                     in Transfer.same-result hl (ground A) env cl ,
                        Transfer.same-result hr (ground A) env cr ,
                        Transfer.same-result hz (ground A) env cz
