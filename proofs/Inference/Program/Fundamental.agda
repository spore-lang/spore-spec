{-# OPTIONS --safe --without-K #-}

-- The fundamental theorem for checked expressions. All syntax cases,
-- including callbacks and guards, use one relation and one call policy.
open import Foundation
open import Data.Dickson using (Fin)
open import Inference.Program.Syntax
open import Inference.Program.Flow using (Table)

module Inference.Program.Fundamental {m : ℕ} (D : Language.Program (Fin m)) (direct : Table m) where

open Language (Fin m)
open import Data.WellFounded using (WF; Acc; below)
open import Arithmetic.Primitive using (When)
open import Inference.Program.Patterns using (Context; Mask; module Scope)
open Scope {Fin m}
open import Inference.Program.Match (Fin m)
open import Inference.Program.Machine D
open import Inference.Program.Typing D direct
open import Inference.Program.Rank D
open Calls direct
open import Inference.Program.Agreement D
open import Inference.Program.Forwarding D renaming (forward to forwarding)
import Evidence.Matrix as M

private
  variable
    s : Owner
    n : Mark
    i d : ℕ
    g : Grade
    a b : Ty
    Γ : Context
    ρ ξ : Env
    t : Term
    v w x y : Value
    l r j h : Job
    R : Rel
    bs : Rows
    gs : Tests

-- Wrapping a computation is independent of the eventual return value.
Prefix : Job → Job → Set
Prefix l j = ∀ k {u} → (j ▷ k) ↝ u → (l ▷ k) ↝ u

before : Produces R j h → Prefix l j → Prefix r h → Produces R l r
before (yield v w p q z) f k = yield v w (λ c u → f c (p c u)) (λ c u → k c (q c u)) z

private
  lookup : at i Γ ≡ hit (a , g) → Envs n Γ ρ ξ →
    Σ Value λ x → Σ Value λ y → (at i ρ ≡ hit x) × (at i ξ ≡ hit y) ×
      Related a x y × Holds g n (mark a x y)
  lookup {i = zero} () nil′
  lookup {i = suc i} () nil′
  lookup {i = zero} refl (extend h q _) = _ , _ , refl , refl , h , q
  lookup {i = suc i} p (extend _ _ e) = lookup {i} p e

  load : at i ρ ≡ hit x → Runs (run (var i) ρ) x
  load {i} {ρ} p k u = move (cong (λ z → then-match z (λ x → hit (return x ▷ k))) p) u

  local-origin : at i Γ ≡ hit (a , g) → origin Γ (var i) ≡ g
  local-origin {i} {Γ} p rewrite p = refl

  -- A result remembers its descent only while the checker has a
  -- structural origin for it. This is also needed at higher-order apps.
  Tracked : Grade → Mark → Ty → Rel
  Tracked g n a x y = Related a x y × Holds g n (mark a x y)

  forget : ∀ {P : Rel} → Produces (λ x y → R x y × P x y) l r → Produces R l r
  forget (yield x y p q (h , _)) = yield x y p q h

  fresh : Produces R l r → Produces (λ x y → R x y × ⊤) l r
  fresh (yield x y p q h) = yield x y p q (h , tt)
  captured : Has s ((a , unknown) ∷ Γ) (app (var (suc i)) (var 0)) b →
    Σ Grade λ g → at i Γ ≡ hit ((a ⇒ b) , g)
  captured (apply′ (local p) (local refl)) = _ , p

  -- Evaluating the forwarding closure, then applying it to u, takes
  -- exactly the original argument to the captured function.
  relay : ∀ {u} → at i ρ ≡ hit x →
    Prefix (apply (closure (app (var (suc i)) (var 0)) ρ) u) (apply x u)
  relay {i} {ρ} {x} {u} p k r =
    move refl (move refl (load {suc i} {u ∷ ρ} p _ (move refl (move refl (move refl r)))))

module Paired (π : Action) (ok : Image.Implements π) where
  open Image π renaming (rows to map-rows; tests to map-tests)

  Callable : Fin m → Value → Value → Set
  Callable f x y = Related (input (D f)) x y →
    Computes (result (D f)) (apply (global f) x) (apply (global (to f)) y)

  Available : Owner → Mark → Set
  Available s n = ∀ f {x y g} → License s f g → Holds g n (mark (input (D f)) x y) → Callable f x y

  private
    functions : Available miss n → ∀ f → Related (input (D f) ⇒ result (D f)) (global f) (global (to f))
    functions available f = available f {g = unknown} tt tt

  mutual
    fundamental : Has s Γ t a → Available s n → Envs n Γ ρ ξ →
      Produces (Tracked (origin Γ t) n a) (run t ρ) (run (term t) ξ)
    fundamental {Γ = Γ} (local {i = i} p) f e with lookup {i} p e | local-origin {i} {Γ} p
    ... | x , y , l , r , h , b | refl = yield x y (load {i} l) (load {i} r) (h , b)
    fundamental num _ _ = yield _ _ (λ _ → move refl) (λ _ → move refl) (scalar _ , tt)
    fundamental bit′ _ _ = yield _ _ (λ _ → move refl) (λ _ → move refl) (scalar _ , tt)
    fundamental single _ _ = yield _ _ (λ _ → move refl) (λ _ → move refl) (trivial , tt)
    fundamental empty-list _ _ = yield _ _ (λ _ → move refl) (λ _ → move refl) (empty′ , tt)
    fundamental (tuple′ h k) f e with fundamental h f e | fundamental k f e
    ... | yield _ _ p q (l , _) | yield _ _ u v (r , _) = yield _ _
      (λ _ z → move refl (p _ (move refl (u _ (move refl z)))))
      (λ _ z → move refl (q _ (move refl (v _ (move refl z))))) (pair′ l r , tt)
    fundamental (item′ h k) f e with fundamental h f e | fundamental k f e
    ... | yield _ _ p q (l , _) | yield _ _ u v (r , _) = yield _ _
      (λ _ z → move refl (p _ (move refl (u _ (move refl z)))))
      (λ _ z → move refl (q _ (move refl (v _ (move refl z))))) (cell′ l r , tt)
    fundamental (left′ h) f e with fundamental h f e
    ... | yield _ _ p q (l , _) = yield _ _
      (λ _ z → move refl (p _ (move refl z))) (λ _ z → move refl (q _ (move refl z))) (first′ l , tt)
    fundamental (right′ h) f e with fundamental h f e
    ... | yield _ _ p q (l , _) = yield _ _
      (λ _ z → move refl (p _ (move refl z))) (λ _ z → move refl (q _ (move refl z))) (second′ l , tt)
    fundamental (leaf′ h) f e with fundamental h f e
    ... | yield _ _ p q (l , _) = yield _ _
      (λ _ z → move refl (p _ (move refl z))) (λ _ z → move refl (q _ (move refl z))) (tip l , tt)
    fundamental (fork′ h) f e with fundamental h f e
    ... | yield _ _ p q (l , _) = yield _ _
      (λ _ z → move refl (p _ (move refl z))) (λ _ z → move refl (q _ (move refl z))) (split′ l , tt)
    fundamental (abstract′ {t = t} h) f e with choose (contract π) t
    ... | keep = yield _ _ (λ _ → move refl) (λ _ → move refl)
      ((λ r → before (forget (fundamental h f (extend r tt e))) (λ _ → move refl) (λ _ → move refl)) , tt)
    ... | forwarding i with captured h
    ...   | g , p with lookup {i} p e
    ...     | x , y , u , v , r , _ = yield _ y (λ _ → move refl) (load {i} v)
      ((λ a → before (r a) (relay {i} u) (λ _ z → z)) , tt)
    fundamental {Γ = Γ} (apply′ {x = fn} h k) f e with fundamental h f e | fundamental k f e
    ... | yield _ _ p q (l , b) | yield _ _ u v (r , _) with l r
    ...   | yield x y j k z = before
      (yield x y j k (z , subterm {origin Γ fn} b (step′ (result-of r j k))))
      (λ _ z → move refl (p _ (move refl (u _ (move refl z)))))
      (λ _ z → move refl (q _ (move refl (v _ (move refl z)))))
    fundamental (bind′ h k) f e with fundamental h f e
    ... | yield _ _ p q (l , b) = before (fresh (forget (fundamental k f (extend l b e))))
      (λ _ z → move refl (p _ (move refl z))) (λ _ z → move refl (q _ (move refl z)))
    fundamental (acquire {f = name} refl) f _ =
      yield _ _ (λ _ → move refl) (λ _ → move refl) (functions f name , tt)
    fundamental (invoke′ {f = name} h license) f e with fundamental h f e
    ... | yield _ _ p q (l , b) = before (fresh (f name license b l))
      (λ _ z → move refl (p _ (move refl z))) (λ _ z → move refl (q _ (move refl z)))
    fundamental (match′ {a = a} {d = d} h rows cover) f e with fundamental h f e
    ... | yield _ _ p q (l , b) = before
      (fresh (select-row rows f e 0 l b (cover (view d a l , tt))))
      (λ _ z → move refl (p _ (move refl z))) (λ _ z → move refl (q _ (move refl z)))

    select-row : ∀ {ms} → Branches s Γ a g b d bs ms → Available s n → Envs n Γ ρ ξ →
      ∀ i {x y} (rel : Related a x y) → Holds g n (mark a x y) → When (M.union ms (view d a rel)) →
      Computes b (select (retry x ρ i bs)) (select (retry y ξ i (map-rows bs)))
    select-row finish _ _ _ _ _ ()
    select-row {a = a} {d = d} (plain {p = p} {l = l} t h rows) f e i {x} {y} r bound cover
      with M.matches l (view d a r) | probe p x in u | probe p y in v | agree t r bound
    ... | false | _ | _ | skip = before (select-row rows f e (suc i) r bound cover)
      (λ k → move (cong (branch _ _ _ _ k) u)) (λ k → move (cong (branch _ _ _ _ k) v))
    ... | true | _ | _ | take env = before (forget (fundamental h f (append env e)))
      (λ k c → move (cong (branch _ _ _ _ k) u) (move refl c))
      (λ k c → move (cong (branch _ _ _ _ k) v) (move refl c))
    select-row {a = a} {d = d} (guarded {p = p} {l = l} t h rows) f e i {x} {y} r bound cover
      with M.matches l (view d a r) | probe p x in u | probe p y in v | agree t r bound
    ... | _ | _ | _ | skip = before (select-row rows f e (suc i) r bound cover)
      (λ k → move (cong (branch _ _ _ _ k) u)) (λ k → move (cong (branch _ _ _ _ k) v))
    ... | _ | _ | _ | take env = before
      (guards-ok h f (append env e) (select-row rows f e (suc i) r bound cover))
      (λ k → move (cong (branch _ _ _ _ k) u)) (λ k → move (cong (branch _ _ _ _ k) v))

    guards-ok : ∀ {l r} → Conditions s Γ gs t b → Available s n → Envs n Γ ρ ξ →
      Computes b (select l) (select r) → Computes b (guards l gs t ρ) (guards r (map-tests gs) (term t) ξ)
    guards-ok (body′ h) f e _ = before (forget (fundamental h f e)) (λ _ → move refl) (λ _ → move refl)
    guards-ok (test′ {x = x} {a = a} {d = d} {p = p} {l = mask} h t more′) f e back with fundamental h f e
    ... | yield a′ b′ l r (rel , bound) with M.matches mask (view d a rel) | probe p a′ in u | probe p b′ in v | agree t rel bound
    ...   | _ | _ | _ | skip = before back
      (λ k c → move refl (l _ (move (cong (branch _ _ _ _ k) u) c)))
      (λ k c → move refl (r _ (move (cong (branch _ _ _ _ k) v) c)))
    ...   | _ | _ | _ | take env = before (guards-ok more′ f (append env e) back)
      (λ k c → move refl (l _ (move (cong (branch _ _ _ _ k) u) c)))
      (λ k c → move refl (r _ (move (cong (branch _ _ _ _ k) v) c)))

  -- Eliminate the recursive assumption using the validated call graph.
  -- Accessibility is consumed at invocation, even if that invocation is
  -- delayed by arbitrarily many intervening lambda applications.
  module Total (bodies : Definitions) (wf : WF Call) where
    private
      call : ∀ f {x y} → Acc Call (f , mark (input (D f)) x y) → Callable f x y
      call f (below smaller) relation =
        before (forget (fundamental (bodies f)
          (λ h {u} {v} {g} edge bound arg → call h {u} {v}
            (smaller _ (accessible (input (D h)) arg , g , edge , bound)) arg)
          (extend relation refl nil′))) (λ _ → move refl)
            (λ k → move (cong (λ d → hit (run (body d) (_ ∷ []) ▷ k)) (ok f)))

      external : Available miss base
      external f _ _ = call f (wf _)

    definition : ∀ f → Related (input (D f) ⇒ result (D f)) (global f) (global (to f))
    definition = functions external

    evaluate : Has miss Γ t a → Envs base Γ ρ ξ → Computes a (run t ρ) (run (term t) ξ)
    evaluate h e = forget (fundamental h external e)

-- The reflexive instance uses precisely the same fundamental theorem.
module Total (bodies : Definitions) (wf : WF Call) where
  module Same = Paired.Total identity unchanged bodies wf
  open Same public using (definition)

  evaluate : Has miss Γ t a → Envs base Γ ρ ξ → Computes a (run t ρ) (run t ξ)
  evaluate {t = t} {a = a} {ρ = ρ} {ξ = ξ} h e =
    subst (λ u → Computes a (run t ρ) (run u ξ)) (identical t) (Same.evaluate h e)

  closed : Has miss [] t a → Computes a (run t []) (run t [])
  closed h = evaluate h nil′
