{-# OPTIONS --safe --without-K #-}

-- compare_heads aligns two suspended matches by comparing tests and
-- results under the same fresh names. Keep the ordered alternatives,
-- the environments of their captures and both failure continuations.
open import Foundation
open import Data.Dickson using (Fin)
open import Data.Decision using (position?)
open import Evidence.Decision using (miss≠hit; nat?)
open import Inference.Program.Syntax

module Inference.Program.Congruence {m : ℕ} (D : Language.Program (Fin m)) where

open Language (Fin m)
open import Inference.Program.Machine D
open import Inference.Program.Continuation D using (detach; append; Pending; pending; module Pending; split; recover; extend)
open import Inference.Program.Match (Fin m) using (probe; found; failed; blocked; module Change; module Rename)
open import Inference.Program.Skeleton (Fin m) using (skeleton; shape)
open import Inference.Program.Transparency D using (Access; module Access)
import Inference.Program.StateEquality D position? as Eq
import Inference.Program.Substitution D as S

private
  variable
    s t a b : State
    x y v : Value
    p : Pattern
    r r′ : Retry
    gs hs : Tests
    u w a′ b′ : Term
    ρ η ξ : Env
    xs ys : Env

-- A failed proof search is not a comparison result. Keep exhaustion
-- distinct, including the ordered rows whose results used the credit.
-- Each generated obligation spends one credit on both sides.
BodyTrace = List (ℕ × ℕ × ℕ)

data Trial (A : Set) : Set where
  proved : A → Trial A
  unsupported : Trial A
  exhausted : BodyTrace → Trial A

private
  _>>=_ : ∀ {A B} → Trial A → (A → Trial B) → Trial B
  proved x >>= f = f x
  unsupported >>= _ = unsupported
  exhausted path >>= _ = exhausted path

  inspect : ∀ {A} → Choice A → Trial A
  inspect (hit a) = proved a
  inspect miss = unsupported

  in-body : ∀ {A} → ℕ → ℕ → Trial A → Trial A
  in-body d i (exhausted ps) = exhausted ((d , d , i) ∷ ps)
  in-body _ _ p = p

  erase : ∀ {A} → Trial A → Choice A
  erase (proved x) = hit x
  erase _ = miss

Same : State → State → Set
Same s t = ∀ {v} → s ↝ (return v ▷ []) → t ↝ (return v ▷ [])

Under : State → State → Set
Under s t = ∀ σ → Same (S.act σ s) (S.act σ t)

private
  step-both : step s ≡ hit a → step t ≡ hit b → Same a b → Same s t
  step-both l r h q = move r (h (suffix (move l stop) q))

  Back : Retry → Retry → Set
  Back r r′ = Same (select r ▷ []) (select r′ ▷ [])

  Body : Term → Term → Env → Env → Set
  Body u w ρ η = Same (run u ρ ▷ []) (run w η ▷ [])

  Guards : Tests → Tests → Term → Term → Env → Env → Set
  Guards gs hs u w ρ η = ∀ r r′ → Back r r′ →
    Same (guards r gs u ρ ▷ []) (guards r′ hs w η ▷ [])

  Binds : Pattern → (Env → Env → Set) → Env → Env → Set
  Binds p R ρ η = ∀ {x xs} → probe p x ≡ found xs → R (xs ++ ρ) (xs ++ η)

  Later : (Env → Env → Set) → Env → Env → Set
  Later R ρ η = ∀ σ → R (S.env σ ρ) (S.env σ η)

  -- Prove the comparison for every successful binding, not just
  -- the values obtainable from the particular open scrutinee.
  fresh : ∀ p (R : Env → Env → Set) ρ η →
    (∀ ξ ζ → Trial (Later R ξ ζ)) → Trial (Later (Binds p R) ρ η)
  fresh p R ρ η compare with skeleton p
  ... | miss = unsupported
  ... | hit (shape z f supply) with probe p z in test
  ...   | found xs = compare (prepare ρ) (prepare η) >>= (proved ∘ use)
    where
      prepare : Env → Env
      prepare ξ = xs ++ S.env (neutral ∘ f) ξ

      realized : ∀ {x ys} τ → S.val τ z ≡ x → probe p x ≡ found ys → S.env τ xs ≡ ys
      realized τ refl e with Change.stable τ p z
      ... | h rewrite test with trans (sym h) e
      ...   | refl = refl

      use : Later R (prepare ρ) (prepare η) → Later (Binds p R) ρ η
      use h σ {x} {ys} e with supply (ys , e) σ
      ... | τ , eq , ok = subst id (cong₂ R (actual ρ) (actual η)) (h τ)
        where
          actual : ∀ ξ → S.env τ (prepare ξ) ≡ ys ++ S.env σ ξ
          actual ξ = trans (Change.append τ xs _) (cong₂ _++_ (realized τ ok e) (Rename.environment f τ σ eq ξ))
  ...   | _ = unsupported

  -- Both sides make exactly the same decision. A failed test
  -- discards every local binding before passing to the next row.
  decide : ∀ p x → Back r r′ → Binds p (Guards gs hs u w) ρ η →
    step s ≡ branch r gs u ρ [] (probe p x) →
    step t ≡ branch r′ hs w η [] (probe p x) →
    (∀ {v} → ¬ (s ≡ (return v ▷ []))) → Same s t
  decide p x next h l r nonfinal with probe p x in e
  ... | found xs = step-both l r (h e _ _ next)
  ... | failed = step-both l r next
  ... | blocked = λ { stop → abort (nonfinal refl) ; (move q _) → abort (miss≠hit (trans (sym l) q)) }

  test-both : ∀ p → Body a′ b′ ρ η → Binds p (Guards gs hs u w) ρ η →
    Guards (check p a′ gs) (check p b′ hs) u w ρ η
  test-both {a′ = a′} {b′ = b′} {ρ = ρ} {η = η} {gs = gs} {hs = hs} {u = u} {w = w}
      p h more r r′ next {v} run′ =
    let l = guard r p gs u ρ ∷ []
        k = guard r′ p hs w η ∷ []
        path = suffix (move refl stop) run′
        x , tested = detach (run a′ ρ ▷ []) l (v , path)
        tail = suffix (append l tested) path
        agree = decide {s = return x ▷ l} {t = return x ▷ k} p x next more refl refl (λ ())
    in move refl (follow (append k (h tested)) (agree tail))

  Rows-at : Rows → Rows → Env → Env → Set
  Rows-at bs cs ρ η = ∀ x i → Back (retry x ρ i bs) (retry x η i cs)

  Compare : Set
  Compare = ∀ s t → Trial (Under s t)

  -- The recursive comparison runs under the original policy. Its
  -- result can be used after the guards acquire further names.
  module Rules (credit : ℕ) (compare : Compare) where
    bodies : ∀ u w ρ η → Trial (Later (Body u w) ρ η)
    bodies u w ρ η = compare (run u ρ ▷ []) (run w η ▷ [])

    tests : ℕ → ∀ gs hs u w ρ η → Trial (Later (Guards gs hs u w) ρ η)
    tests row done done u w ρ η = do
      h ← in-body credit row (bodies u w ρ η)
      proved λ σ r r′ _ → step-both refl refl (h σ)
    tests row (check p x gs) (check q y hs) u w ρ η with Eq.pattern-eq p q
    ... | no _ = unsupported
    ... | yes refl = do
      h ← bodies x y ρ η
      more ← fresh p (Guards gs hs u w) ρ η (tests row gs hs u w)
      proved λ σ → test-both p (h σ) (more σ)
    tests _ _ _ _ _ _ _ = unsupported

    rows : ℕ → ∀ bs cs ρ η → Trial (Later (Rows-at bs cs) ρ η)
    rows _ end end ρ η = proved λ _ _ _ → λ { (move () _) }
    rows row (arm p gs u bs) (arm q hs w cs) ρ η with Eq.pattern-eq p q
    ... | no _ = unsupported
    ... | yes refl = do
      h ← fresh p (Guards gs hs u w) ρ η (tests row gs hs u w)
      rest ← rows (suc row) bs cs ρ η
      proved λ σ x i → decide p x (rest σ x (suc i)) (h σ) refl refl (λ ())
    rows _ _ _ _ _ = unsupported

    retries : ∀ r r′ → Trial (∀ σ → Back (S.resume σ r) (S.resume σ r′))
    retries (retry x ρ i bs) (retry y η j cs) with Eq.value-eq x y | nat? i j
    ... | yes refl | yes refl = do
      rest ← rows i bs cs ρ η
      proved λ σ → rest σ (S.val σ x) i
    ... | _ | _ = unsupported

    -- The retry already points to the *next* alternative.
    guarded-row : Retry → ℕ
    guarded-row (retry _ _ zero _) = zero
    guarded-row (retry _ _ (suc i) _) = i

    matches : Compare
    matches (select r ▷ []) (select r′ ▷ []) = retries r r′
    matches (return x ▷ guard r p gs u ρ ∷ []) (return y ▷ guard r′ q hs w η ∷ [])
        with Eq.value-eq x y | Eq.pattern-eq p q
    ... | yes refl | yes refl = do
      rest ← retries r r′
      h ← fresh p (Guards gs hs u w) ρ η (tests (guarded-row r) gs hs u w)
      proved λ σ → decide p (S.val σ x) (rest σ) (h σ) refl refl (λ ())
    ... | _ | _ = unsupported
    matches _ _ = unsupported

module Search (boundary : Access) (n : ℕ) where
  open Access boundary using (module Read; module ToFull)

  private
    before : ∀ {s t a b} → s ↝ a → t ↝ b → Under a b → Under s t
    before l r h σ p = follow (S.steps σ r) (h σ (suffix (S.steps σ l) p))

    -- A nested match can be suspended inside another test. Cut
    -- both executions at that head. Prove the two consumers agree
    -- with its result as one fresh variable, then supply it.
    consumers : ∀ {s t} (l : Pending s) (r : Pending t) →
      Under (Pending.core l) (Pending.core r) →
      Under (Pending.consumer l) (Pending.consumer r) → Under s t
    consumers l r h k σ {v} path =
      let x , q = recover σ (Pending.core l) (Pending.outside l) (Pending.reached l) (v , path)
          tail = suffix (Pending.supply l σ q []) path
      in follow (Pending.supply r σ (h σ q) []) (k (extend x σ) tail)

    heads : ℕ → Compare → Compare
    heads credit deeper x y with Eq.state? x y
    ... | yes refl = proved λ _ p → p
    ... | no _ = Rules.matches credit deeper x y

    compare-pending : ℕ → Compare → ∀ {s t} → Pending s → Pending t → Trial (Under s t)
    compare-pending credit deeper l@(pending x [] _) r@(pending y [] _) =
      Rules.matches credit deeper x y >>= λ h → proved (consumers l r h λ _ p → p)
    compare-pending credit deeper l r = do
      h ← heads credit deeper (Pending.core l) (Pending.core r)
      k ← deeper (Pending.consumer l) (Pending.consumer r)
      proved (consumers l r h k)

    align : ℕ → Compare → ∀ {s t} → Read.End s → Read.End t → Trial (Under s t)
    align credit deeper (Read.endpoint x l _ _) (Read.endpoint y r _ _) with Eq.state? x y
    ... | yes refl = proved (before (ToFull.steps l) (ToFull.steps r) λ _ p → p)
    ... | no _ = compare-pending credit deeper (split (ToFull.steps l)) (split (ToFull.steps r))

    -- Spore checks identical inputs before the credit guard. Resolve
    -- local indices first: the two telescopes can be in different orders.
    last : Compare
    last (run (var i) ρ ▷ []) (run (var j) η ▷ []) with at i ρ in l | at j η in r
    ... | miss | _ = unsupported
    ... | hit _ | miss = unsupported
    ... | hit x | hit y with Eq.value-eq x y
    ...   | yes refl = proved (before (variable-step l) (variable-step r) λ _ p → p)
      where
        variable-step : ∀ {k a ξ} → at k ξ ≡ hit a → (run (var k) ξ ▷ []) ↝ (return a ▷ [])
        variable-step e = move (cong (λ t → then-match t λ z → hit (return z ▷ [])) e) stop
    ...   | no _ = exhausted []
    last s t with Eq.state? s t
    ... | yes refl = proved λ _ p → p
    ... | no _ = exhausted []

  search : ℕ → Compare
  search zero = last
  search (suc d) s t = do
    a ← inspect (Read.stop-at n s)
    b ← inspect (Read.stop-at n t)
    align (suc d) (search d) a b

  -- Syntactically equal stops already share the same key. For two
  -- distinct pending states compare every remaining alternative.
  align-pending : ∀ s t → Choice (Under s t)
  align-pending s t = erase (Rules.matches (suc n) (search n) s t)
