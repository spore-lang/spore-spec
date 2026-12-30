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
open import Inference.Program.Patterns using (Context)
open import Inference.Program.Machine D
open import Inference.Program.Relation D public
import Inference.Program.Flow as Flow

data Mark : Set where
  mark : Ty → Value → Value → Mark

base : Mark
base = mark unit one one

private
  variable
    a b i : Ty
    x y u v f h : Value
    n j k : Mark
    g : Grade
    Γ Δ : Context
    ρ ξ ρ′ ξ′ : Env

data Child : Mark → Mark → Set where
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

open Flow.Measure Below join public
module Calls = Flow.Order Below join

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

accessible : ∀ a {x y} → Related a x y → Acc Below (mark a x y)
accessible a r = close (ready a r)

data Envs (n : Mark) : Context → Env → Env → Set where
  nil′ : Envs n [] [] []
  extend : Related a x y → Holds g n (mark a x y) → Envs n Γ ρ ξ →
    Envs n ((a , g) ∷ Γ) (x ∷ ρ) (y ∷ ξ)

append : Envs n Γ ρ ξ → Envs n Δ ρ′ ξ′ → Envs n (Γ ++ Δ) (ρ ++ ρ′) (ξ ++ ξ′)
append nil′ e = e
append (extend h l es) e = extend h l (append es e)
