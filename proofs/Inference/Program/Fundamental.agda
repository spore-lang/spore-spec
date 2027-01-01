{-# OPTIONS --safe --without-K #-}

-- The fundamental theorem for checked expressions. All syntax cases,
-- including callbacks and guards, use one relation and one call policy.
open import Foundation
open import Data.Dickson using (Fin)
open import Inference.Program.Syntax
open import Inference.Program.Flow using (Table; source)

module Inference.Program.Fundamental {m : ℕ} (D : Language.Program (Fin m)) (direct : Table m) where

open Language (Fin m)
open import Data.WellFounded using (WF; Acc; below)
open import Arithmetic.Primitive using (When)
open import Inference.Program.Patterns using (Context; Origin; free; Mask; module Scope)
open Scope {Fin m}
open import Inference.Program.Match (Fin m)
open import Inference.Program.Machine D
import Inference.Program.Progress D as Progress
open import Inference.Program.Continuation D using (Finishes)
open import Inference.Program.Typing D direct
open import Inference.Program.Rank D
open Calls direct
open import Inference.Program.Telescope D
open import Inference.Program.Agreement D
open import Inference.Program.Forwarding D renaming (forward to forwarding)
import Evidence.Matrix as M

private
  variable
    s : Owner
    n : Axes
    i d : ℕ
    g : Origin
    a b : Ty
    Γ : Context
    ρ ξ : Env
    t : Term
    v w x y : Value
    l r j h : Job
    R : Rel
    bs : Rows
    gs : Tests

private
  lookup : at i Γ ≡ hit (a , g) → Envs n Γ ρ ξ →
    Σ Value λ x → Σ Value λ y → (at i ρ ≡ hit x) × (at i ξ ≡ hit y) ×
      Related a x y × Holds g n (mark a x y)
  lookup {i = zero} () nil′
  lookup {i = suc i} () nil′
  lookup {i = zero} refl (extend h q _) = _ , _ , refl , refl , h , q
  lookup {i = suc i} p (extend _ _ e) = lookup {i} p e

  local-origin : at i Γ ≡ hit (a , g) → origin Γ (var i) ≡ g
  local-origin {i} {Γ} p rewrite p = refl

  -- A result remembers its descent only while the checker has a
  -- structural origin for it. This is also needed at higher-order apps.
  Tracked : Origin → Axes → Ty → Rel
  Tracked g n a x y = Related a x y × Holds g n (mark a x y)

  forget : ∀ {P : Rel} → Produces (λ x y → R x y × P x y) l r → Produces R l r
  forget (yield x y p q (h , _)) = yield x y p q h

  fresh : Produces R l r → Produces (λ x y → R x y × ⊤) l r
  fresh (yield x y p q h) = yield x y p q (h , tt)

  -- Evaluating the forwarding closure, then applying it to u, takes
  -- exactly the original argument to the captured function.
  relay : ∀ {u} → at i ρ ≡ hit x →
    Prefix (apply (closure (app (var (suc i)) (var 0)) ρ) u) (apply x u)
  relay {i} {ρ} {x} {u} p k r =
    move refl (supply (load {suc i} {u ∷ ρ} p) (load {0} refl) k r)

module Paired (π : Action) (ok : Image.Implements π) where
  open Image π renaming (rows to map-rows; tests to map-tests)

  Callable : Fin m → Env → Env → Set
  Callable f xs ys = let d = D f in
    Values (domains d) xs ys →
    Computes (result d) (run (code d) (push xs [])) (run (term (code d)) (push ys []))

  Available : Owner → Axes → Set
  Available s n = ∀ f {xs ys os} → License s f os →
    (∀ i → Holds (source os i) n (sizes (domains (D f)) xs ys i)) → Callable f xs ys

  private
    named : Available s n → ∀ f {a as} → domains (D f) ≡ a ∷ as → License s f [] →
      Related (a ⇒ arrows as (result (D f))) (global f) (global (to f))
    named ready f {a} {as} shape permit {x} {y} h =
      let d = D f
          enter = λ ts t v j → hit (run (bind-all (later-domains ts) t) (v ∷ []) ▷ j)
      in before
      (abstract-all as (result d) (code d) (term (code d)) (x ∷ []) (y ∷ [])
        (λ {xs} {ys} k → ready f {os = []} permit (λ _ → tt)
          (subst (λ ts → Values ts (x ∷ xs) (y ∷ ys)) (sym shape) (actual h k))))
      (λ j → move (cong (λ ts → enter ts (code d) x j) shape))
      (λ j → move (trans (cong (λ u → hit (run (body u) (y ∷ []) ▷ j)) (ok f))
        (cong (λ ts → enter ts (term (code d)) y j) shape)))

    record Actuals (n : Axes) (Γ : Context) (ρ ξ : Env) (ts : List Term) (as : List Ty) : Set where
      constructor supplied
      field
        xs ys : Env
        left-run : Evaluated ρ as ts xs
        right-run : Evaluated ξ as (terms ts) ys
        typed : Values as xs ys
        bounds : ∀ i → Holds (source (map (origin Γ) ts) i) n (sizes as xs ys i)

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
    ... | yield _ _ p q (l , ll) | yield _ _ u v (r , rr) = yield _ _
      (λ _ z → move refl (p _ (move refl (u _ (move refl z)))))
      (λ _ z → move refl (q _ (move refl (v _ (move refl z))))) (pair′ l r , ll , rr)
    fundamental (item′ h k) f e with fundamental h f e | fundamental k f e
    ... | yield _ _ p q (l , ll) | yield _ _ u v (r , rr) = yield _ _
      (λ _ z → move refl (p _ (move refl (u _ (move refl z)))))
      (λ _ z → move refl (q _ (move refl (v _ (move refl z))))) (cell′ l r , ll , rr)
    fundamental (left′ h) f e with fundamental h f e
    ... | yield _ _ p q (l , ll) = yield _ _
      (λ _ z → move refl (p _ (move refl z))) (λ _ z → move refl (q _ (move refl z))) (first′ l , ll)
    fundamental (right′ h) f e with fundamental h f e
    ... | yield _ _ p q (l , ll) = yield _ _
      (λ _ z → move refl (p _ (move refl z))) (λ _ z → move refl (q _ (move refl z))) (second′ l , ll)
    fundamental (leaf′ h) f e with fundamental h f e
    ... | yield _ _ p q (l , ll) = yield _ _
      (λ _ z → move refl (p _ (move refl z))) (λ _ z → move refl (q _ (move refl z))) (tip l , ll)
    fundamental (fork′ h) f e with fundamental h f e
    ... | yield _ _ p q (l , ll) = yield _ _
      (λ _ z → move refl (p _ (move refl z))) (λ _ z → move refl (q _ (move refl z))) (split′ l , ll)
    fundamental (abstract′ {t = t} h) f e with choose (contract π) t
    ... | keep = yield _ _ (λ _ → move refl) (λ _ → move refl)
      ((λ r → before (forget (fundamental h f (extend r tt e))) (λ _ → move refl) (λ _ → move refl)) , tt)
    ... | forwarding i with captured h
    ...   | g , p with lookup {i} p e
    ...     | x , y , u , v , r , _ = yield _ y (λ _ → move refl) (load {i} v)
      ((λ a → before (r a) (relay {i} u) (λ _ z → z)) , tt)
    fundamental {Γ = Γ} {n = n} (apply′ {x = fn} h k) f e with fundamental h f e | fundamental k f e
    ... | yield _ _ p q (l , b) | yield _ _ u v (r , _) with l r
    ...   | yield x y j k z = before
      (yield x y j k (z , subterm {origin Γ fn} {n} b (result-of r j k)))
      (supply p u) (supply q v)
    fundamental (bind′ h k) f e with fundamental h f e
    ... | yield _ _ p q (l , b) = before (fresh (forget (fundamental k f (extend l b e))))
      (λ _ z → move refl (p _ (move refl z))) (λ _ z → move refl (q _ (move refl z)))
    -- A named callback can escape and receive any related argument.
    -- A licence that requires descent at this point cannot justify it.
    fundamental (acquire {f = name} shape license) f _ =
      yield _ _ (λ _ → move refl) (λ _ → move refl) (named f name shape license , tt)
    fundamental {Γ = Γ} (invoke′ {f = name} {xs = ts} h license) f e with actuals h f e
    ... | supplied xs ys p q rel bounds = let d = D name in
      before (fresh (f name {xs} {ys} {map (origin Γ) ts} license bounds rel))
        (invoke-body name (domains d) (result d) (code d) refl p)
        (invoke-body (to name) (domains d) (result d) (term (code d)) (ok name) q)
    fundamental (match′ {a = a} {d = d} h rows cover) f e with fundamental h f e
    ... | yield _ _ p q (l , b) = before
      (fresh (select-row rows f e 0 l b (cover (view d a l , tt))))
      (λ _ z → move refl (p _ (move refl z))) (λ _ z → move refl (q _ (move refl z)))

    actuals : ∀ {ts as} → Arguments s Γ ts as → Available s n → Envs n Γ ρ ξ →
      Actuals n Γ ρ ξ ts as
    actuals none′ _ _ = supplied [] [] done′ done′ no-values (λ _ → tt)
    actuals (arg′ h k) f e with fundamental h f e | actuals k f e
    ... | yield x y p q (l , b) | supplied xs ys u v r a =
      supplied (x ∷ xs) (y ∷ ys) (given p u) (given q v) (actual l r)
        λ { zero → b ; (suc i) → a i }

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
      call : ∀ f {xs ys} → Acc Call (f , sizes (domains (D f)) xs ys) → Callable f xs ys
      call f (below smaller) relation =
        forget (fundamental (bodies f)
          (λ h {us} {vs} {os} edge bound arg → call h {us} {vs}
            (smaller _ (use {gs = os} edge (prepared arg) bound)) arg)
          (enter relation))

      -- Once the entire group is total, a subderivation can be
      -- replayed in its original owner and local environment.
      available : Available s n
      available f {xs} {ys} _ _ = call f {xs} {ys} (wf _)

    definition : ∀ f {a as} → domains (D f) ≡ a ∷ as →
      Related (a ⇒ arrows as (result (D f))) (global f) (global (to f))
    definition f shape = named {s = miss} {n = base} available f shape tt

    -- A dependent return can call the same source declaration again.
    -- Its argument order and size bounds come from the ordinary
    -- application rule, including arguments supplied by higher-order code.
    module Inputs {ts as} (h : Arguments s Γ ts as) (e : Envs n Γ ρ ξ) where
      open Actuals (actuals h available e) public

    -- The typed subject of a later match still has its structural
    -- origin. Agreement needs that fact to recover the full telescope.
    tracked : Has s Γ t a → Envs n Γ ρ ξ →
      Produces (Tracked (origin Γ t) n a) (run t ρ) (run (term t) ξ)
    tracked h = fundamental h available

    evaluate : Has s Γ t a → Envs n Γ ρ ξ → Computes a (run t ρ) (run (term t) ξ)
    evaluate h e = forget (tracked h e)

-- The reflexive instance uses precisely the same fundamental theorem.
module Total (bodies : Definitions) (wf : WF Call) where
  module Same = Paired.Total identity unchanged bodies wf
  open Same public using (definition)

  evaluate : Has s Γ t a → Envs n Γ ρ ξ → Computes a (run t ρ) (run t ξ)
  evaluate {t = t} {a = a} {ρ = ρ} {ξ = ξ} h e =
    subst (λ u → Computes a (run t ρ) (run u ξ)) (identical t) (Same.evaluate h e)

  -- The result relation is an invariant of the whole state, including
  -- a pending call or the retry continuation of a failed guard.
  preserve : Has s Γ t a → Envs n Γ ρ ξ →
    Progress.Preserved (Related a) (run t ρ ▷ []) (run t ξ ▷ [])
  preserve h e = Progress.produced (evaluate h e)

  terminates : Has miss Γ t a → Envs base Γ ρ ξ → Finishes (run t ρ ▷ [])
  terminates h e = let p = preserve h e in Progress.Preserved.lhs p , Progress.Preserved.run-l p

  results : Has miss Γ t a → Envs base Γ ρ ξ →
    (run t ρ ▷ []) ↝ (return v ▷ []) → (run t ξ ▷ []) ↝ (return w ▷ []) → Related a v w
  results h e = Progress.Trace.results (preserve h e)

  closed : Has miss [] t a → Computes a (run t []) (run t [])
  closed h = evaluate {n = base} h nil′
