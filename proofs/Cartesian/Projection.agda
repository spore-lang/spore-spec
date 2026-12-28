{-# OPTIONS --safe --without-K #-}

-- Full application of a dimension block. First consult the stored
-- faces. If none fires, expose the head and beta-reduce a lambda.
-- A stuck variable retains its coordinates and view at the call site.
module Cartesian.Projection where

open import Foundation
open import Cartesian.Faces using (Dim; var; Face; Holds; surface; merge; _·_; bound; free; act-assoc)
open import Cartesian.Decision using (Decide; choice?; holds?; block)
import Cartesian.Cover as DNF
import Cartesian.Clauses as Clauses
open import Cartesian.Uniform using (world; move; _⇒_)
open import Cartesian.Kripke using (carry)
open import Cartesian.SideTerms using (module Syntax)
open import Cartesian.BoundaryTerms using (Heads; module Terms)
open import Cartesian.BoundaryRules using (module Source)

module Over {K T} (H : Heads K T) {I Δ} (a : Source.TypeIndex H I Δ)
    {φ} (w : Source.Rows H I Δ φ) (ok : Source.AtType.Well H I Δ a w) (L : Set) where
  open Source H I Δ
  open AtType a using (Introduces; checked-body; module Checked)
  open Checked w ok using (typed; common)
  open Terms H
  open Syntax K using (sub)
  private
    variable
      V W : Set

  data Cube : Set₁ where
    variable₀ : L → Cube
    lam : (b : Term) → Introduces w b → Cube
    alias : Cube → Cube
    eta : Cube → Cube

  -- Left injection denotes a neutral At, right a computed term.
  Form : Set → Set
  Form V = L ⊎ Expr V
  Typed : (Δ → Dim V) → (I → Dim V) → Form V → Set
  Typed ρ σ (inl _) = ⊤
  Typed ρ σ (inr t) = tag t ≡ sub (merge σ ρ) a

  head : Cube → (Δ → Dim V) → (I → Dim V) → Form V
  head (variable₀ x) _ _ = inl x
  head (lam b _) ρ σ = inr (replace (merge σ ρ) b)
  head (alias p) = head p
  head (eta p) = head p

  branch : (ρ : Δ → Dim V) (σ : I → Dim V) → Holds φ σ → Expr V
  branch ρ σ h = replace (merge σ ρ) (side w σ h)
  -- Decide the boundary before using the fallback. Only the latter
  -- depends on the head, so alias and eta preserve even a stuck test.
  private
    choose : (ρ : Δ → Dim V) (σ : I → Dim V) → Dec (Holds φ σ) → Form V → Form V
    choose ρ σ (yes h) _ = inr (branch ρ σ h)
    choose ρ σ (no _) t = t

  whnf : Cube → (Δ → Dim V) → (I → Dim V) → Form V
  whnf p ρ σ = choose ρ σ (holds? φ σ) (head p ρ σ)

  typed-head : ∀ p (ρ : Δ → Dim V) σ → Typed ρ σ (head p ρ σ)
  typed-head (variable₀ x) _ _ = tt
  typed-head (lam b good) = fst (checked-body w b good)
  typed-head (alias p) = typed-head p
  typed-head (eta p) = typed-head p

  subject-reduction : ∀ p (ρ : Δ → Dim V) σ → Typed ρ σ (whnf p ρ σ)
  subject-reduction p ρ σ with holds? φ σ
  ... | yes h = typed ρ σ h
  ... | no _ = typed-head p ρ σ

  on-face : ∀ p (ρ : Δ → Dim V) σ h → whnf p ρ σ ≡ inr (branch ρ σ h)
  on-face p ρ σ h with holds? φ σ
  ... | yes k = cong inr (common ρ σ k h)
  ... | no m = abort (m h)

  β : ∀ b (good : Introduces w b) (ρ : Δ → Dim V) σ → whnf (lam b good) ρ σ ≡ inr (replace (merge σ ρ) b)
  β b good ρ σ with holds? φ σ
  ... | yes h = cong inr (sym (snd (checked-body w b good) ρ σ h))
  ... | no _ = refl

  δ : ∀ p (ρ : Δ → Dim V) σ → whnf (alias p) ρ σ ≡ whnf p ρ σ
  δ p ρ σ = refl
  η : ∀ p (ρ : Δ → Dim V) σ → whnf (eta p) ρ σ ≡ whnf p ρ σ
  η p ρ σ = refl

  -- The second pass can make a different, earlier clause fire.
  -- The resumed neutral projection uses the *original* view.
  module Move {V W} (τ : V → Dim W) (ρ : Δ → Dim V) (σ : I → Dim V)
      (ρ′ : Δ → Dim W) (σ′ : I → Dim W)
      (ambient-eq : ∀ x → (τ · ρ) x ≡ ρ′ x) (formal-eq : ∀ i → (τ · σ) i ≡ σ′ i) where
    resume : Form V → Form W
    resume (inl x) = whnf (variable₀ x) ρ′ σ′
    resume (inr t) = inr (replace τ t)

    private
      step : world V (merge σ ρ) ⇒ world W (merge σ′ ρ′)
      step = move τ λ { (bound i) → formal-eq i ; (free x) → ambient-eq x }
      later : ∀ ψ → Holds ψ σ → Holds ψ σ′
      later ψ = carry {w = world V σ} {world W σ′} (move τ formal-eq) (surface ψ)
      chosen-again : ∀ {ψ} (c : Rows ψ) h → side c σ h ≡ side c σ′ (later ψ h)
      chosen-again empty ()
      chosen-again (entry _) _ = refl
      chosen-again (more c d) (inl h) = chosen-again c h
      chosen-again (more c d) (inr k) = chosen-again d k

      after-head : ∀ p → resume (head p ρ σ) ≡ whnf p ρ′ σ′
      after-head (variable₀ _) = refl
      after-head (lam b good) = trans (cong inr (moves step b)) (sym (β b good ρ′ σ′))
      after-head (alias p) = after-head p
      after-head (eta p) = after-head p

    stable : ∀ p → resume (whnf p ρ σ) ≡ whnf p ρ′ σ′
    stable p with holds? φ σ
    ... | no _ = after-head p
    ... | yes h = trans (cong inr (trans (moves step (side w σ h))
      (cong (replace (merge σ′ ρ′)) (chosen-again w h)))) (sym (on-face p ρ′ σ′ (later φ h)))

    computed : ∀ p t → whnf p ρ σ ≡ inr (replace (merge σ ρ) t) →
      whnf p ρ′ σ′ ≡ inr (replace (merge σ′ ρ′) t)
    computed p t e = trans (sym (stable p)) (trans (cong resume e) (cong inr (moves step t)))

    -- In particular, equality of computed forms is stable even
    -- when substitution first exposes an endpoint or an overlap.
    congruent : ∀ p q → whnf p ρ σ ≡ whnf q ρ σ → whnf p ρ′ σ′ ≡ whnf q ρ′ σ′
    congruent p q e = trans (sym (stable p)) (trans (cong resume e) (stable q))

  module Later {V W} (τ : V → Dim W) (ρ : Δ → Dim V) (σ : I → Dim V) =
    Move τ ρ σ (τ · ρ) (τ · σ) (λ _ → refl) (λ _ → refl)

  -- Fresh comparison, with all ambient names still available.
  ambient : Δ → Dim Xs
  ambient x = var (free x)
  formal : I → Dim Xs
  formal i = var (bound i)
  fresh : Cube → Form Xs
  fresh p = whnf p ambient formal
  Same : Cube → Cube → Set₁
  Same p q = ∀ {V} (ρ : Δ → Dim V) σ → whnf p ρ σ ≡ whnf q ρ σ

  specialize : ∀ p q → fresh p ≡ fresh q → Same p q
  specialize p q e ρ σ = Later.congruent (merge σ ρ) ambient formal p q e

  compare : Decide L → Decide Xs → ∀ p q → Same p q ⊎ (¬ Same p q)
  compare dl dx p q with choice? dl (equal dx) (fresh p) (fresh q)
  ... | yes e = inl (specialize p q e)
  ... | no n = inr λ h → n (h ambient formal)

  -- The weak-head form determines every future reduction. The
  -- original beta witness and choice of boundary are not needed.
  module Generic (t : Form Xs) where
    at : (ρ : Δ → Dim V) (σ : I → Dim V) → Form V
    at ρ σ = Later.resume (merge σ ρ) ambient formal t
    applied : ∀ p → fresh p ≡ t → ∀ (ρ : Δ → Dim V) σ → at ρ σ ≡ whnf p ρ σ
    applied p refl ρ σ = Later.stable (merge σ ρ) ambient formal p

  -- Check the eta-expanded candidate just once per surviving target
  -- clause. As in the kernel, expose the first active *source* wall.
  -- All unassigned formal and ambient coordinates stay fresh.
  module Against (di : Decide I) (dΔ : Decide Δ) (p : Cube) where
    module C = DNF I di
    module F = Clauses di
    private
      variable
        χ : Face I

    Agrees : Rows χ → Set₁
    Agrees {χ} t = ∀ {V} (ρ : Δ → Dim V) σ (h : Holds χ σ) →
      whnf p ρ σ ≡ inr (replace (merge σ ρ) (side t σ h))

    Failure : Rows χ → Set
    Failure {χ} t = Σ (I → Dim Xs) λ σ → Σ (Holds χ σ) λ h →
      ¬ (whnf p ambient σ ≡ inr (replace (merge σ ambient) (side t σ h)))

    private
      names : C.Clause → I → Dim Xs
      names c = formal · C.point c
      Test : Term → C.Clause → Set
      Test b c = whnf p ambient (names c) ≡ inr (replace (merge (names c) ambient) b)

      test : ∀ b c → Dec (Test b c)
      test b c with whnf p ambient (names c)
      ... | inl _ = no λ ()
      ... | inr t with equal (block di dΔ) t (replace (merge (names c) ambient) b)
      ...   | yes h = yes (cong inr h)
      ...   | no n = no (n ∘ inr-injective)

      Every : Term → C.Cover → Set
      Every b cs = ∀ {c} → At c cs → Test b c
      failed : Term → C.Cover → Set
      failed b cs = Σ C.Clause λ c → At c cs × (¬ Test b c)
      cons : ∀ {b c cs} → Test b c → Every b cs → Every b (c ∷ cs)
      cons h rest k with C.view k
      ... | inl refl = h
      ... | inr l = rest l
      scan : ∀ b cs → Every b cs ⊎ failed b cs
      scan b [] = inl (λ ())
      scan b (c ∷ cs) with test b c
      ... | no n = inr (c , here , n)
      ... | yes h with scan b cs
      ...   | inr (d , k , n) = inr (d , there k , n)
      ...   | inl rest = inl (cons {b} h rest)

      factor : ∀ c (ρ : Δ → Dim V) σ → C.Fits c σ → ∀ i → (merge σ ρ · names c) i ≡ σ i
      factor c ρ σ h i = trans (act-assoc (merge σ ρ) formal (C.point c i)) (C.factor c h i)

      extend : ∀ χ b → Every b (F.clauses χ) → Agrees (entry {φ = χ} b)
      extend χ b e ρ σ h with F.include χ h
      ... | c , k , m = Move.computed (merge σ ρ) ambient (names c) ρ σ
        (λ _ → refl) (factor c ρ σ m) p b (e k)

    verify : (t : Rows χ) → Agrees t ⊎ Failure t
    verify empty = inl λ _ _ ()
    verify (entry {φ = χ} b) with scan b (F.clauses χ)
    ... | inl e = inl (extend χ b e)
    ... | inr (c , k , n) = inr (names c , C.post χ formal (F.recover χ (c , k , F.live χ k)) , n)
    verify (more b d) with verify b
    ... | inr (σ , h , n) = inr (σ , inl h , n)
    ... | inl g with verify d
    ...   | inr (σ , h , n) = inr (σ , inr h , n)
    ...   | inl h = inl λ ρ σ → λ where
      (inl u) → g ρ σ u
      (inr v) → h ρ σ v

    reject : (t : Rows χ) → Failure t → ¬ Agrees t
    reject t (σ , h , n) e = n (e ambient σ h)

-- Ordinary substitution for neutral dimension functions, including
-- the let-bound cube introduced by view adaptation. The substitute
-- can itself be a definition, an abstraction or another variable.
module Substitute {K T} (H : Heads K T) {I Δ} (a : Source.TypeIndex H I Δ)
    {φ} (w : Source.Rows H I Δ φ) (ok : Source.AtType.Well H I Δ a w)
    {L N : Set} (θ : L → Over.Cube H a w ok N) where
  module P = Over H a w ok L
  module Q = Over H a w ok N
  private
    variable
      V : Set

  apply : P.Cube → Q.Cube
  apply (P.variable₀ x) = θ x
  apply (P.lam b good) = Q.lam b good
  apply (P.alias p) = Q.alias (apply p)
  apply (P.eta p) = Q.eta (apply p)

  resume : (Δ → Dim V) → (I → Dim V) → P.Form V → Q.Form V
  resume ρ σ (inl x) = Q.whnf (θ x) ρ σ
  resume ρ σ (inr t) = inr t

  private
    expose : ∀ p (ρ : Δ → Dim V) σ → ¬ Holds φ σ → resume ρ σ (P.head p ρ σ) ≡ Q.head (apply p) ρ σ
    expose (P.variable₀ x) ρ σ m with holds? φ σ
    ... | yes h = abort (m h)
    ... | no _ = refl
    expose (P.lam _ _) _ _ _ = refl
    expose (P.alias p) = expose p
    expose (P.eta p) = expose p

  stable : ∀ p (ρ : Δ → Dim V) σ → resume ρ σ (P.whnf p ρ σ) ≡ Q.whnf (apply p) ρ σ
  stable p ρ σ with holds? φ σ
  ... | yes h = refl
  ... | no m = expose p ρ σ m

  congruent : ∀ p q → P.fresh p ≡ P.fresh q → Q.Same (apply p) (apply q)
  congruent p q e ρ σ = trans (sym (stable p ρ σ))
    (trans (cong (resume ρ σ) (P.specialize p q e ρ σ)) (stable q ρ σ))
