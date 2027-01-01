{-# OPTIONS --safe --without-K #-}

-- A comparison may be blocked by control flow on just one side.
-- Reuse the typing derivation to check every still possible exit.
-- The result is a proof about the original ordered machine, with
-- its actual recursive calls, captures and failure continuations.
open import Foundation
open import Data.Dickson using (Fin)
open import Inference.Program.Syntax
open import Inference.Program.Flow using (Table)
import Inference.Program.Replay as R

module Inference.Program.Guarded {m : ℕ} (D : Language.Program (Fin m))
    (direct : Table m) (q : R.Query m) where

open Language (Fin m) hiding (check)
module Q = R.Query q
open R.Review m D direct q using (Typed; module Typed)
open import Inference.Program.Patterns using (Origin; Context)
open Inference.Program.Patterns.Scope {Fin m} using (origin)
open import Inference.Program.Typing D direct
open import Inference.Program.Machine D
open import Inference.Program.Continuation D using (Finishes)
open import Inference.Program.Execution D using (module Goal)
open import Inference.Program.Telescope D using (Prefix)
open import Inference.Program.Match (Fin m) using (Result; found; failed; blocked; probe; module Change; module Rename)
open import Inference.Program.Rank D using (Envs; base; extend; nil′; append; Related; mark; Holds; yield; view)
open import Inference.Program.Agreement D using (agree; Outcome; take; skip)
open import Inference.Program.Constructor D using (variables; prefix; supplied; outside)
import Inference.Program.Substitution D as S
open import Data.Decision using (position?; All; prepend)
open import Evidence.Matrix using (gather)
open import Inference.Program.Literals D using (support; layers)
open import Inference.Program.Partition D (support Q.left-end Q.right-end Q.witness)
  using (module Apart; cells; covers)
import Inference.Program.Facts D as F
open import Inference.Program.Factor (Fin m) using (patch)
open import Inference.Program.Transparency D using (unrestricted)

private
  _>>=_ = then-match
  depth = layers Q.left-end Q.right-end Q.witness
  Assignment = ℕ → Value
  variable
    Γ Δ : Context
    a : Ty
    g : Origin
    t : Term
    bs : Rows
    gs : Tests
    p : Pattern
    xs ys ρ ξ η : Env
    σ : Assignment
    l j : Job
    v x y : Value
    r : Result

-- This implication is composed structurally. Existence of the run is
-- supplied once, by the fundamental theorem at the actual caller.
Answer : Env → Job → Set
Answer ρ j = ∀ {v} → (j ▷ []) ↝ (return v ▷ []) →
  Finishes (run Q.left-end ρ ▷ []) → Finishes (run Q.right-end ρ ▷ []) →
  ((run Q.left-end ρ ▷ []) ↝ (return v ▷ [])) ×
  ((run Q.right-end ρ ▷ []) ↝ (return v ▷ []))

private
  before : Answer ρ j → Prefix l j → Answer ρ l
  before a p q = a (suffix (p [] stop) q)

  record Scope : Set where
    constructor scope
    field
      caller locals : Env
      facts : List F.Fact
  open Scope

  shift : (ℕ → ℕ) → Scope → Scope
  shift i (scope ρ ξ fs) =
    let σ = neutral ∘ i
    in scope (S.env σ ρ) (S.env σ ξ) (map (F.reindex (patch σ i)) fs)

  data Instance (c : Scope) : Env → Env → Set where
    real : ∀ σ → F.Valid σ (facts c) → Instance c (S.env σ (caller c)) (S.env σ (locals c))

  -- Keep the complete telescope of a successful open probe. A
  -- suspended pattern reserves one new slot per typed capture.
  reserve : Scope → ℕ → Scope
  reserve c n = let z = shift (n +_) c in record z { locals = variables 0 n ++ locals z }

  push : Scope → Context → Result → Scope
  push c Δ (found xs) = record c { locals = xs ++ locals c }
  push c Δ _ = reserve c (length Δ)

  count : Envs base Δ xs ys → length xs ≡ length Δ
  count nil′ = refl
  count (extend _ _ e) = cong suc (count e)

  supply : ∀ c xs σ → F.Valid σ (facts c) →
    Instance (reserve c (length xs)) (S.env σ (caller c)) (xs ++ S.env σ (locals c))
  supply (scope ρ ξ fs) xs σ h with
    real {reserve (scope ρ ξ fs) (length xs)} (prefix xs σ)
      (F.rename (length xs +_) {fs} (outside xs σ) h)
  ... | z rewrite Change.append (prefix xs σ) (variables 0 (length xs)) (Change.env (neutral ∘ (length xs +_)) ξ)
      | Rename.environment (length xs +_) (prefix xs σ) σ (outside xs σ) ρ
      | Rename.environment (length xs +_) (prefix xs σ) σ (outside xs σ) ξ | supplied xs σ = z

  enter : ∀ c r σ → F.Valid σ (facts c) → Change.Stable σ r (found xs) → Envs base Δ xs ys →
    Instance (push c Δ r) (S.env σ (caller c)) (xs ++ S.env σ (locals c))
  enter c (found xs) σ h refl e rewrite sym (Change.append σ xs (locals c)) = real σ h
  enter _ failed _ _ () _
  enter {xs} c blocked σ h _ e =
    subst (λ n → Instance (reserve c n) _ _) (count e) (supply c xs σ h)

  -- A tuple guard can test several independent computations. The
  -- same typing derivation supplies both runs. Determinism identifies
  -- their values with the components of the cell chosen for the pair.
  record Bundle (Γ : Context) (t : Term) (ξ : Env) (v : Value) (fs : List F.Fact) : Set where
    constructor bundle
    field
      entries : List F.Fact
      realize : ∀ {η σ} → Envs base Γ (S.env σ ξ) η →
        Runs (run t (S.env σ ξ)) (S.val σ v) → F.Valid σ fs → F.Valid σ entries
  open Bundle

  collect : Typed → Has miss Γ t a → ∀ ξ v fs → Bundle Γ t ξ v fs
  collect {Γ} {a = product a b} d (tuple′ {x = x} {y = y} h k) ξ (pack tuple u v) fs =
    bundle (F.equate (product a b) (put tuple x y) ξ (pack tuple u v) ∷ entries left-b) proof
    where
    right-b = collect d k ξ v fs
    left-b = collect d h ξ u (entries right-b)
    proof : ∀ {η σ} → Envs base Γ (S.env σ ξ) η →
      Runs (run (put tuple x y) (S.env σ ξ)) (S.val σ (pack tuple u v)) → F.Valid σ fs →
      F.Valid σ (F.equate (product a b) (put tuple x y) ξ (pack tuple u v) ∷ entries left-b)
    proof e p valid with Typed.Total.evaluate d h e | Typed.Total.evaluate d k e
    ... | yield _ _ l _ _ | yield _ _ r _ _ with
      unique (complete p) (move refl (l _ (move refl (r _ (move refl stop)))))
    ...   | refl = prepend p (realize left-b e l (realize right-b e r valid))
  collect {t = t} {a} d h ξ v fs = bundle (F.equate a t ξ v ∷ fs) (λ _ p z → prepend p z)

  -- A suspended computation is total at each actual input. Instead
  -- of assuming what it returns, split its *typed* result using the
  -- same covering family as the caller. Keep the equation linking
  -- this fresh value to the original computation for nested uses.
  extend-result : Typed → Has miss Γ t a → Scope → Value → Scope
  extend-result d h c x =
    let z = shift Apart.odd c
    in record z { facts = entries (collect d h (locals z) (Apart.L.val x) (facts z)) }

  data Reached (P : Scope → Value → Set) : Env → Env → Value → Set where
    seen : ∀ c v σ → F.Valid σ (facts c) → P c v →
      Reached P (S.env σ (caller c)) (S.env σ (locals c)) (S.val σ v)

  introduce : ∀ {P} d (ty : Has miss Γ t a) c v σ τ → F.Valid σ (facts c) →
    Envs base Γ (S.env σ (locals c)) η →
    Runs (run t (S.env σ (locals c))) (S.val τ v) →
    P (extend-result d ty c v) (Apart.L.val v) →
    Reached P (S.env σ (caller c)) (S.env σ (locals c)) (S.val τ v)
  introduce {Γ = Γ} {t = t} {a = a} {P = P} d ty c v σ τ h env path ok with
    seen {P} (extend-result d ty c v) (Apart.L.val v) (Apart.merge τ σ)
      (realize (collect d ty (Apart.R.env (locals c)) (Apart.L.val v)
        (map (F.reindex (patch (neutral ∘ Apart.odd) Apart.odd)) (facts c)))
        (subst (λ ξ → Envs base Γ ξ _) (sym (R′.environment (locals c))) env)
        (subst₂-runs path)
        (F.rename Apart.odd {facts c} (Apart.second τ σ) h)) ok
    where
    module L = Rename Apart.even (Apart.merge τ σ) τ (Apart.first τ σ)
    module R′ = Rename Apart.odd (Apart.merge τ σ) σ (Apart.second τ σ)
    subst₂-runs : Runs (run t (S.env σ (locals c))) (S.val τ v) →
      F.Fact.Real (F.equate a t (Apart.R.env (locals c)) (Apart.L.val v)) (Apart.merge τ σ)
    subst₂-runs p rewrite L.value v | R′.environment (locals c) = p
  ... | answer rewrite Rename.value Apart.even (Apart.merge τ σ) τ (Apart.first τ σ) v
                     | Rename.environment Apart.odd (Apart.merge τ σ) σ (Apart.second τ σ) (caller c)
                     | Rename.environment Apart.odd (Apart.merge τ σ) σ (Apart.second τ σ) (locals c) = answer

  Continue : Context → Scope → Term → Ty → (Scope → Value → Set) → Set
  Continue Γ c t a P = ∀ {ρ ξ η x y} → Instance c ρ ξ → Envs base Γ ξ η → Runs (run t ξ) x →
    Related a x y → Reached P ρ ξ x

  consider : Typed → ℕ → ∀ c → Has miss Γ t a → ∀ P → (∀ z v → Choice (P z v)) → Choice (Continue Γ c t a P)
  consider {Γ} {t} {a} d n c ty P next with F.resolve unrestricted (facts c) n (run t (locals c))
  ... | miss = miss
  ... | hit (F.decided v cert) = do
    p ← next c v
    hit λ { (real σ h) _ runs _ → subst (Reached P _ _) (sym (cert σ h runs)) (seen c v σ h p) }
  ... | hit F.pending = do
    all ← gather (λ v → next (extend-result d ty c v) (Apart.L.val v)) (cells depth a)
    hit (used all)
    where
    used : All (λ v → P (extend-result d ty c v) (Apart.L.val v)) (cells depth a) → Continue Γ c t a P
    used all (real σ h) env runs rel with covers depth a rel
    ... | v , i , τ , eq = subst (Reached P _ _) eq
      (introduce {P = P} d ty c v σ τ h env (subst (Runs _) (sym eq) runs) (all i))

  -- Only a stable outcome can prune an exit. For a guarded row even
  -- certain pattern success still requires checking the retry.
  success : ∀ {A : Set} r → Choice A → Choice (∀ {σ xs} → Change.Stable σ r (found xs) → A)
  success failed _ = hit λ ()
  success _ h = then-match h λ a → hit λ _ → a

  failure : ∀ {A : Set} r → Choice A → Choice (∀ {σ} → Change.Stable σ r failed → A)
  failure (found _) _ = hit λ ()
  failure _ h = then-match h λ a → hit λ _ → a

  -- Every continuation takes the *original* caller. Only successful
  -- tests extend the local environment for the rest of this arm.
  Checked : Scope → Context → (Env → Env → Set) → Set
  Checked c Γ W = ∀ {ρ ξ η} → Instance c ρ ξ → Envs base Γ ξ η → W ρ ξ

  Safe : Scope → Context → Term → Set
  Safe c Γ t = Checked c Γ (λ ρ ξ → Answer ρ (run t ξ))

  TestsOK : Scope → Context → Tests → Term → Set
  TestsOK c Γ gs t = Checked c Γ λ ρ ξ → ∀ {back} →
    Answer ρ (select back) → Answer ρ (guards back gs t ξ)

  RowsOK : Scope → Context → Value → Ty → Origin → Rows → Set
  RowsOK c Γ b a g bs = ∀ σ → F.Valid σ (facts c) → ∀ {η} → Envs base Γ (S.env σ (locals c)) η →
    ∀ i {y} → let x = S.val σ b in Related a x y → Holds g base (mark a x y) →
    Answer (S.env σ (caller c)) (select (retry x (S.env σ (locals c)) i bs))

  -- Rows and guards have one dispatch rule. Agreement recovers the
  -- bindings from the real value, not from a guessed branch index.
  dispatch : ∀ {k s u back} {c : Scope} {σ : Assignment} {j : Job} →
    F.Valid σ (facts c) → Envs base Γ (S.env σ (locals c)) η → Outcome base Δ k s u → Change.Stable σ r s →
    (∀ {xs ys} → Change.Stable σ r (found xs) →
      Instance (push c Δ r) (S.env σ (caller c)) (xs ++ S.env σ (locals c)) →
      Envs base (Δ ++ Γ) (xs ++ S.env σ (locals c)) (ys ++ η) →
      Answer (S.env σ (caller c)) (guards back gs t (xs ++ S.env σ (locals c)))) →
    (Change.Stable σ r failed → Answer (S.env σ (caller c)) (select back)) →
    (∀ {z} → branch back gs t (S.env σ (locals c)) [] s ≡ hit z → (j ▷ []) ↝ z) →
    Answer (S.env σ (caller c)) j
  dispatch _ e skip h pass fail step′ q = fail h (suffix (step′ refl) q)
  dispatch {c = c} {σ} valid e (take env) h pass fail step′ q =
    pass h (enter c _ σ valid h env) (append env e) (suffix (step′ refl) q)

  lift : ∀ {c Γ t} → Safe c Γ t → TestsOK c Γ done t
  lift h i e _ = before (h i e) (λ _ → move refl)

  choose : ∀ {A : Set} → Choice A → Choice A → Choice A
  choose (hit x) _ = hit x
  choose miss y = y

  joint : ℕ → ∀ c Γ t → Choice (Safe c Γ t)
  joint fuel c Γ t = do
    let module G = F.Compare unrestricted (facts c) fuel (run Q.left-end (caller c) ▷ []) (run Q.right-end (caller c) ▷ [])
                        (run t (locals c) ▷ [])
    yes l , yes r ← G.examine position? fuel
      where _ → miss
    hit λ { (real σ valid) e p u w →
      let a , b , _ = G.finish (l , r) σ (G.enough σ valid (u , w , _ , p)) p in a , b }

Cell : Env → Set
Cell ρ = Safe (scope ρ ρ []) Q.Γ Q.witness

apply-cell : ∀ {sample} → Cell sample → ∀ σ → Envs base Q.Γ (S.env σ sample) ξ →
  Answer (S.env σ sample) (run Q.witness (S.env σ sample))
apply-cell h σ = h (real σ λ ())

module Check (typed : Typed) (fuel : ℕ) where
  open Typed.Total.Same typed using (tracked)

  private
    -- All three constructs run their subject with its original
    -- derivation and then resume at the result seen at this input.
    resume-at : ∀ {c P} (W : Env → Env → Set) → Has miss Γ t a → Continue Γ c t a P →
      (∀ z v σ → F.Valid σ (facts z) → P z v → ∀ {η y} →
        let ξ = S.env σ (locals z)
            x = S.val σ v
        in Envs base Γ ξ η → Runs (run t ξ) x → Related a x y →
          Holds (origin Γ t) base (mark a x y) → W (S.env σ (caller z)) ξ) → Checked c Γ W
    resume-at W h next k i e with tracked h e
    ... | yield _ _ path _ (l , b) with next i e path l
    ...   | seen z v σ valid p = k z v σ valid p e path l b

    mutual
      check : ∀ c → Has miss Γ t Q.carrier → Choice (Safe c Γ t)
      check {Γ} {t} c h = choose (joint fuel c Γ t) (split c h)

      split : ∀ c → Has miss Γ t Q.carrier → Choice (Safe c Γ t)
      split {Γ} {t} c (bind′ {x = x} {a = a} {t = y} h k) = do
        let Δ = (a , origin Γ x) ∷ []
            extended = λ z v → push z Δ (found (v ∷ []))
        next ← consider typed fuel c h (λ z v → Safe (extended z v) (Δ ++ Γ) y)
          (λ z v → check (extended z v) k)
        hit (resume-at (λ ρ ξ → Answer ρ (run t ξ)) h next λ z v σ valid body-ok e p l b →
          before (body-ok (real σ valid) (extend l b e)) (λ _ r → move refl (p _ (move refl r))))
      split {Γ} {t} c (match′ {x = x} {a = a} {bs = rs} h bs _) = do
        next ← consider typed fuel c h (λ z v → RowsOK z Γ v a (origin Γ x) rs)
          (λ z v → rows z v bs)
        hit (resume-at (λ ρ ξ → Answer ρ (run t ξ)) h next λ z v σ valid go e p l b →
          before (go σ valid e 0 l b) (λ _ r → move refl (p _ (move refl r))))
      split _ _ = miss

      rows : ∀ {d ms} c b → Branches miss Γ a g Q.carrier d bs ms → Choice (RowsOK c Γ b a g bs)
      rows c b finish = hit λ { σ valid e i h k (move () _) }
      rows c b (plain {p = p} {Δ = Δ} f h rest) = do
        let r = probe p b
        next ← success r (check (push c Δ r) h)
        retry′ ← failure r (rows c b rest)
        hit λ σ valid e i l k →
          dispatch {r = r} {c = c} {σ} valid e (agree f l k) (Change.stable σ p b)
            (λ w j t → before (next {σ} w j t) (λ _ → move refl))
            (λ w → retry′ {σ} w σ valid e (suc i) l k) (λ q → move q stop)
      rows c b (guarded {p = p} {Δ = Δ} f h rest) = do
        let r = probe p b
        next ← success r (tests (push c Δ r) h)
        retry′ ← rows c b rest
        hit λ σ valid e i l k →
          let back = retry′ σ valid e (suc i) l k
          in dispatch {r = r} {c = c} {σ} valid e (agree f l k) (Change.stable σ p b)
            (λ w j t → next {σ} w j t back) (λ _ → back) (λ q → move q stop)

      tests : ∀ c → Conditions miss Γ gs t Q.carrier → Choice (TestsOK c Γ gs t)
      tests c (body′ h) = then-match (check c h) λ k → hit (lift k)
      tests {Γ} {gs} {t} c (test′ {x = x} {a = a} {p = p} {Δ = Δ} {gs = more} h f rest) = do
        let need = λ z v → TestsOK (push z Δ (probe p v)) (Δ ++ Γ) more t
        next ← consider typed fuel c h
          (λ z v → ∀ {σ xs} → Change.Stable σ (probe p v) (found xs) → need z v)
          (λ z v → success (probe p v) (tests (push z Δ (probe p v)) rest))
        hit (resume-at (λ ρ ξ → ∀ {back} → Answer ρ (select back) → Answer ρ (guards back gs t ξ))
          h next λ z v σ valid go e path l k back →
          dispatch {r = probe p v} {c = z} {σ} valid e (agree f l k) (Change.stable σ p v)
            (λ w j t → go {σ} w j t back) (λ _ → back)
            (λ q → move refl (path _ (move q stop))))

  verify : ∀ ρ → Choice (Cell ρ)
  verify ρ = check (scope ρ ρ []) (Typed.witness-ok typed)
