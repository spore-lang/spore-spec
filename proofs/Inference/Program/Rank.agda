{-# OPTIONS --safe --without-K #-}

-- A structural argument can contain a function. Its representation size
-- bounds neither its results nor the heights of all the trees it returns.
-- Instead order pairs of related values by typed projections, including
-- application. Every descent into a callback result requires both runs.
open import Inference.Program.Syntax

module Inference.Program.Rank {Name : Set} (D : Language.Program Name) where

open import Foundation
open Language Name
open import Data.WellFounded using (Acc; below; descend)
open import Inference.Program.Patterns using (Context; Origin; parameters; free; input-at;
  under-input; from-fields; Projection; first-slot; second-slot; applied; project)
open import Inference.Program.Machine D
open import Inference.Program.Relation D public
import Inference.Program.Flow as Flow
open Flow using (source; position)
import Data.Matrix as M
import Data.Structural as S

data Mark : Set where
  mark : Ty → Value → Value → Mark
  -- The function being applied is a separate axis. A saved callback
  -- may be smaller even when none of the explicit arguments are.
  callee : Value → Mark

private
  variable
    a b i : Ty
    x y u v f h : Value
    n j k : Mark
    g : Origin
    Γ Δ : Context
    ρ ξ ρ′ ξ′ : Env

data Child : Mark → Mark → Set where
  saved : ∀ {t ρ i} → at i ρ ≡ hit f → Child (callee f) (callee (closure t ρ))
  hd : Child (mark a x y) (mark (list a) (pack item x u) (pack item y v))
  tl : Child (mark (list a) u v) (mark (list a) (pack item x u) (pack item y v))
  proj₁ : Child (mark a x y) (mark (product a b) (pack tuple x u) (pack tuple y v))
  proj₂ : Child (mark b u v) (mark (product a b) (pack tuple x u) (pack tuple y v))
  from-l : Child (mark a x y) (mark (sum a b) (wrap left x) (wrap left y))
  from-r : Child (mark b x y) (mark (sum a b) (wrap right x) (wrap right y))
  payload : Child (mark a x y) (mark (tree a i) (wrap left x) (wrap left y))
  branches : Child (mark (i ⇒ tree a i) f h) (mark (tree a i) (wrap right f) (wrap right h))
  result-of : Related a u v → Runs (apply f u) x → Runs (apply h v) y →
    Child (mark b x y) (mark (a ⇒ b) f h)

data Below : Mark → Mark → Set where
  step′ : Child j n → Below j n
  via : Child j n → Below k j → Below k n

join : Flow.Transitive Below
join (step′ h) q = via h q
join (via h p) q = via h (join p q)

Axes = ℕ → Mark
module Size = S.Measure Below join

-- When the scrutinee was assembled by the caller, its provenance is
-- stored per field. In particular a fresh tuple contributes no strict
-- relation between its components and the original input.
Holds : Origin → Axes → Mark → Set
Holds free _ _ = ⊤
Holds (input-at i) n v = n i ≡ v
Holds (under-input i) n v = Below v (n i)
Holds (from-fields g k) n (mark (product a b) (pack tuple x u) (pack tuple y v)) =
  Holds g n (mark a x y) × Holds k n (mark b u v)
Holds (from-fields g k) n (mark (list a) (pack item x u) (pack item y v)) =
  Holds g n (mark a x y) × Holds k n (mark (list a) u v)
Holds (from-fields g _) n (mark (sum a b) (wrap left x) (wrap left y)) = Holds g n (mark a x y)
Holds (from-fields g _) n (mark (sum a b) (wrap right x) (wrap right y)) = Holds g n (mark b x y)
Holds (from-fields g _) n (mark (tree a i) (wrap left x) (wrap left y)) = Holds g n (mark a x y)
Holds (from-fields g _) n (mark (tree a i) (wrap right x) (wrap right y)) =
  Holds g n (mark (i ⇒ tree a i) x y)
Holds (from-fields _ _) _ _ = ⊤

private
  -- Only ordinary inputs can justify data projections.
  position-of : Child j (mark a x y) → Projection
  position-of hd = first-slot
  position-of tl = second-slot
  position-of proj₁ = first-slot
  position-of proj₂ = second-slot
  position-of from-l = first-slot
  position-of from-r = first-slot
  position-of payload = first-slot
  position-of branches = first-slot
  position-of (result-of _ _ _) = applied

subterm : ∀ {g n a x y z} → Holds g n (mark a x y) →
  (p : Child z (mark a x y)) → Holds (project g (position-of p)) n z
subterm {free} _ _ = tt
subterm {input-at _} {z = z} h p = subst (Below z) (sym h) (step′ p)
subterm {under-input _} h p = join h (step′ p)
subterm {from-fields _ _} h hd = fst h
subterm {from-fields _ _} h tl = snd h
subterm {from-fields _ _} h proj₁ = fst h
subterm {from-fields _ _} h proj₂ = snd h
subterm {from-fields _ _} h from-l = h
subterm {from-fields _ _} h from-r = h
subterm {from-fields _ _} h payload = h
subterm {from-fields _ _} h branches = h
subterm {from-fields _ _} _ (result-of _ _ _) = tt

module Calls {m} (t : Flow.Table m) where
  open Flow.Order Below join t public

  private
    justify : ∀ g i o {x y} → Flow.Claim g i o → Holds o x y → Size.Holds g (x i) y
    justify unknown _ _ _ _ = tt
    justify weak _ _ refl p = p
    justify strong _ _ refl p = p

  use : ∀ {h f x y gs} → Flow.Edges.Edge t f h gs →
    (∀ j → Acc Below (y j)) → (∀ j → Holds (source gs j) x (y j)) → Call (h , y) (f , x)
  use {x = x} {y} {gs} (A , p , known) ready holds = A , p , (λ i → ready (position i)) ,
    λ i j → justify (M.entry A i j) (position i) (source gs (position j)) {x} {y (position j)}
      (known i j) (holds (position j))

base : Axes
base _ = mark unit one one

private
  close : Acc Child n → Acc Below n
  close (below sub) = below λ where
    _ (step′ e) → close (sub _ e)
    _ (via e p) → descend (close (sub _ e)) p

  -- The graph may carry runs with different derivations. Their endpoints
  -- coincide with the runs supplied by the logical relation.
  same : ∀ {l r} {R : Rel} (c : Produces R l r) → Runs l x → Runs r y →
    Acc Child (mark b (lhs c) (rhs c)) → Acc Child (mark b x y)
  same c p q t with unique (complete (run-l c)) (complete p) | unique (complete (run-r c)) (complete q)
  ... | refl | refl = t

  Ready : (a : Ty) → Set
  Ready a = ∀ {x y} → Related a x y → Acc Child (mark a x y)

  spine : Ready a → Ready (list a)
  spine rec empty′ = below λ _ ()
  spine rec (cell′ l r) = below λ where
    _ hd → rec l
    _ tl → spine rec r

  heights : Ready a → Ready (tree a i)
  heights rec (tip l) = below λ { _ payload → rec l }
  heights rec (split′ f) = below λ where
    _ branches → below λ where
      _ (result-of h p q) → same (f h) p q (heights rec (related (f h)))

  ready : ∀ a → Ready a
  ready int _ = below λ _ ()
  ready bool _ = below λ _ ()
  ready unit _ = below λ _ ()
  ready (product a b) (pair′ l r) = below λ where
    _ proj₁ → ready a l
    _ proj₂ → ready b r
  ready (sum a b) (first′ l) = below λ { _ from-l → ready a l }
  ready (sum a b) (second′ r) = below λ { _ from-r → ready b r }
  ready (list a) = spine (ready a)
  ready (tree a i) = heights (ready a)
  ready (a ⇒ b) f = below λ where
    _ (result-of h p q) → same (f h) p q (ready b (related (f h)))

  -- Captures descend structurally through the actual environment.
  -- No hypothesis about the callback's output is needed here.
  mutual
    smaller : ∀ v z → Child z (callee v) → Acc Child z
    smaller (closure _ ρ) _ (saved {i = i} p) = in-env ρ i p

    in-env : ∀ ρ i → at i ρ ≡ hit f → Acc Child (callee f)
    in-env [] _ ()
    in-env (v ∷ _) zero refl = below (smaller v)
    in-env (_ ∷ ρ) (suc i) p = in-env ρ i p

-- A composed descent from a closure cannot end at an input mark.
saved-only : Below j (callee f) → Σ Value λ v → j ≡ callee v
saved-only (step′ (saved _)) = _ , refl
saved-only (via (saved _) p) = saved-only p

callee-accessible : ∀ v → Acc Below (callee v)
callee-accessible v = close (below (smaller v))

accessible : ∀ a {x y} → Related a x y → Acc Below (mark a x y)
accessible a r = close (ready a r)

data Envs (n : Axes) : Context → Env → Env → Set where
  nil′ : Envs n [] [] []
  extend : Related a x y → Holds g n (mark a x y) → Envs n Γ ρ ξ →
    Envs n ((a , g) ∷ Γ) (x ∷ ρ) (y ∷ ξ)

-- Query parameters carry no descent assumptions. Reverse only this
-- free telescope. Rank facts for recursive calls stay in their own
-- environment and are reconstructed by the corresponding execution.
reverse-inputs : ∀ ts {ρ ξ} → Envs base (map (λ a → a , free) ts) ρ ξ →
  Envs base (map (λ a → a , free) ts) ξ ρ
reverse-inputs [] nil′ = nil′
reverse-inputs (a ∷ ts) (extend h _ e) = extend (converse a h) tt (reverse-inputs ts e)

append : ∀ {n} → Envs n Γ ρ ξ → Envs n Δ ρ′ ξ′ → Envs n (Γ ++ Δ) (ρ ++ ρ′) (ξ ++ ξ′)
append nil′ e = e
append (extend h l es) e = extend h l (append es e)

-- Actuals are kept in source order while the scope of the curried
-- body starts at the most recent binder.
push : Env → Env → Env
push [] ρ = ρ
push (x ∷ xs) ρ = push xs (x ∷ ρ)

data Values : List Ty → Env → Env → Set where
  no-values : Values [] [] []
  actual : ∀ {as} → Related a x y → Values as ρ ξ → Values (a ∷ as) (x ∷ ρ) (y ∷ ξ)

sizes : List Ty → Env → Env → Axes
sizes (a ∷ as) (x ∷ xs) (y ∷ ys) zero = mark a x y
sizes (_ ∷ as) (_ ∷ xs) (_ ∷ ys) (suc i) = sizes as xs ys i
sizes _ _ _ _ = mark unit one one

prepared : ∀ {as} → Values as ρ ξ → ∀ i → Acc Below (sizes as ρ ξ i)
prepared no-values _ = accessible unit trivial
prepared (actual {a = a} h _) zero = accessible a h
prepared (actual _ k) (suc i) = prepared k i

enter : ∀ {as} → Values as ρ ξ →
  Envs (sizes as ρ ξ) (parameters id as []) (push ρ []) (push ξ [])
enter h = put-all id h (λ _ → refl) nil′
  where
  put-all : ∀ {as us vs n Γ ρ ξ} next → Values as us vs →
    (∀ i → n (next i) ≡ sizes as us vs i) → Envs n Γ ρ ξ →
    Envs n (parameters next as Γ) (push us ρ) (push vs ξ)
  put-all next no-values _ e = e
  put-all next (actual x k) ok e =
    put-all (next ∘ suc) k (λ i → ok (suc i)) (extend x (ok zero) e)
