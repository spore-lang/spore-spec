{-# OPTIONS --safe --without-K #-}

-- Face::cover in dimensions.rs. A clause here lists assignments
-- instead of using a map. Repeated equal bindings are immaterial.
-- Intersections with inconsistent bindings never enter the result.
open import Foundation
open import Cartesian.Decision using (Decide)

module Cartesian.Clauses {I : Set} (eq : Decide I) where

open import Cartesian.Faces using (Face; const; at; meet; join; Dim; end; Holds; var; act-dim; act-assoc;
  _+ᵈ_; bound; free; _·_)
open import Cartesian.Cover I eq

private
  variable
    V : Set
    a b c : Clause
    cs ds : Cover
    σ : I → Dim V

  Live : Cover → Set
  Live cs = ∀ {a} → At a cs → Fits a (point a)

  cons : Fits a (point a) → Live cs → Live (a ∷ cs)
  cons h l i with view i
  ... | inl refl = h
  ... | inr j = l j

  first : Fits a σ → Satisfies (a ∷ cs) σ
  first h = _ , here , h

  later : Satisfies cs σ → Satisfies (a ∷ cs) σ
  later (c , i , h) = c , there i , h

  cases : Satisfies (a ∷ cs) σ → Fits a σ ⊎ Satisfies cs σ
  cases (u , i , h) with view i
  ... | inl refl = inl h
  ... | inr j = inr (u , j , h)

  covered? : (cs : Cover) (c : Clause) → Dec (Satisfies cs (point c))
  covered? [] c = no (λ { (_ , () , _) })
  covered? (a ∷ cs) c with fits? a (point c)
  ... | yes h = yes (first h)
  ... | no n with covered? cs c
  ...   | yes h = yes (later h)
  ...   | no m = no λ p → reject (cases p)
    where
      reject : Fits a (point c) ⊎ Satisfies cs (point c) → ⊥
      reject (inl u) = n u
      reject (inr v) = m v

  -- Delete the old clauses subsumed by c, then append c.
  prune : Cover → Clause → Cover
  prune [] c = c ∷ []
  prune (a ∷ cs) c with fits? c (point a)
  ... | yes _ = prune cs c
  ... | no _ = a ∷ prune cs c

  last : (cs : Cover) → Fits c σ → Satisfies (prune cs c) σ
  last [] h = first h
  last {c = c} (a ∷ cs) h with fits? c (point a)
  ... | yes _ = last cs h
  ... | no _ = later (last cs h)

  retain : (cs : Cover) (c : Clause) → Satisfies cs σ → Satisfies (prune cs c) σ
  retain [] _ (_ , () , _)
  retain (a ∷ cs) c h with fits? c (point a) | cases h
  ... | yes e | inl p = last cs (absorb c a e p)
  ... | yes _ | inr q = retain cs c q
  ... | no _  | inl p = first p
  ... | no _  | inr q = later (retain cs c q)

  or-later : Satisfies cs σ ⊎ Fits c σ → Satisfies (a ∷ cs) σ ⊎ Fits c σ
  or-later (inl h) = inl (later h)
  or-later (inr h) = inr h

  from-prune : (cs : Cover) (c : Clause) → Satisfies (prune cs c) σ → Satisfies cs σ ⊎ Fits c σ
  from-prune [] c h with cases h
  ... | inl p = inr p
  ... | inr (_ , () , _)
  from-prune (a ∷ cs) c h with fits? c (point a)
  ... | yes _ = or-later (from-prune cs c h)
  ... | no _ with cases h
  ...   | inl p = inl (first p)
  ...   | inr q = or-later (from-prune cs c q)

  prune-live : (cs : Cover) (c : Clause) → Live cs → Fits c (point c) → Live (prune cs c)
  prune-live [] _ l h = cons h (λ ())
  prune-live (a ∷ cs) c l h with fits? c (point a)
  ... | yes _ = prune-live cs c (λ i → l (there i)) h
  ... | no _ = cons (l here) (prune-live cs c (λ i → l (there i)) h)

  insert : Cover → Clause → Cover
  insert cs c with consistent? c | covered? cs c
  ... | no _ | _ = cs
  ... | yes _ | yes _ = cs
  ... | yes _ | no _ = prune cs c

  keep-live : (cs : Cover) (c : Clause) → Live cs → Live (insert cs c)
  keep-live cs c l with consistent? c | covered? cs c
  ... | no _ | _ = l
  ... | yes _ | yes _ = l
  ... | yes h | no _ = prune-live cs c l h

  keep : (cs : Cover) (c : Clause) → Satisfies cs σ → Satisfies (insert cs c) σ
  keep cs c p with consistent? c | covered? cs c
  ... | no _ | _ = p
  ... | yes _ | yes _ = p
  ... | yes _ | no _ = retain cs c p

  put : (cs : Cover) (c : Clause) → Fits c σ → Satisfies (insert cs c) σ
  put cs c p with consistent? c | covered? cs c
  ... | no n | _ = abort (n (generic c p))
  ... | yes _ | yes (a , i , h) = a , i , absorb a c h p
  ... | yes _ | no _ = last cs p

  from-insert : (cs : Cover) (c : Clause) → Satisfies (insert cs c) σ → Satisfies cs σ ⊎ Fits c σ
  from-insert cs c p with consistent? c | covered? cs c
  ... | no _ | _ = inl p
  ... | yes _ | yes _ = inl p
  ... | yes _ | no _ = from-prune cs c p

  collect : Cover → Cover → Cover
  collect cs [] = cs
  collect cs (c ∷ ds) = collect (insert cs c) ds

  live-collect : (cs ds : Cover) → Live cs → Live (collect cs ds)
  live-collect cs [] l = l
  live-collect cs (c ∷ ds) l = live-collect (insert cs c) ds (keep-live cs c l)

  union : (cs ds : Cover) → Satisfies cs σ ⊎ Satisfies ds σ → Satisfies (collect cs ds) σ
  union cs [] (inl h) = h
  union cs [] (inr (_ , () , _))
  union cs (c ∷ ds) (inl h) = union (insert cs c) ds (inl (keep cs c h))
  union cs (c ∷ ds) (inr h) with cases h
  ... | inl p = union (insert cs c) ds (inl (put cs c p))
  ... | inr q = union (insert cs c) ds (inr q)

  from-union : (cs ds : Cover) → Satisfies (collect cs ds) σ → Satisfies cs σ ⊎ Satisfies ds σ
  from-union cs [] h = inl h
  from-union cs (c ∷ ds) h with from-union (insert cs c) ds h
  ... | inr p = inr (later p)
  ... | inl p with from-insert cs c p
  ...   | inl q = inl q
  ...   | inr q = inr (first q)

clauses : Face I → Cover
clauses (const true) = [] ∷ []
clauses (const false) = []
clauses (at x b) = ((x , b) ∷ []) ∷ []
clauses (meet p q) = collect [] (intersections (clauses p) (clauses q))
clauses (join p q) = collect (clauses p) (clauses q)

live : ∀ φ → Live (clauses φ)
live (const true) = cons tt (λ ())
live (const false) ()
live (at x b) = cons (generic ((x , b) ∷ []) {σ = λ _ → end {I} b} (refl , tt)) (λ ())
live (meet p q) = live-collect [] (intersections (clauses p) (clauses q)) (λ ())
live (join p q) = live-collect (clauses p) (clauses q) (live p)

include : ∀ φ → Holds φ σ → Satisfies (clauses φ) σ
include (const true) _ = first tt
include (const false) ()
include (at x b) h = first (h , tt)
include (meet p q) (u , v) with include p u | include q v
... | a , i , l | b , j , r = union [] _ (inr ((a ++ b) , together i j , append l r))
include (join p q) (inl h) = union (clauses p) (clauses q) (inl (include p h))
include (join p q) (inr h) = union (clauses p) (clauses q) (inr (include q h))

recover : ∀ φ → Satisfies (clauses φ) σ → Holds φ σ
recover (const true) _ = tt
recover (const false) (_ , () , _)
recover (at x b) h with cases h
... | inl p = fst p
... | inr (_ , () , _)
recover (meet p q) h with from-union [] (intersections (clauses p) (clauses q)) h
... | inl (_ , () , _)
... | inr (c , i , e) with separate (clauses p) (clauses q) i
...   | a , b , j , k , refl with split a e
...     | u , v = recover p (a , j , u) , recover q (b , k , v)
recover (join p q) h with from-union (clauses p) (clauses q) h
... | inl u = inl (recover p u)
... | inr v = inr (recover q v)

-- The kernel stores one conjunction with each elaborated body.
-- The empty and singleton tails below retain the order of the list.
clause : Clause → Face I
clause [] = const true
clause ((x , b) ∷ cs) = meet (at x b) (clause cs)

formula : Cover → Face I
formula [] = const false
formula (c ∷ cs) = join (clause c) (formula cs)

private
  emit : (c : Clause) → Fits c σ → Holds (clause c) σ
  emit [] h = h
  emit (_ ∷ c) (e , h) = e , emit c h

parse : (c : Clause) → Holds (clause c) σ → Fits c σ
parse [] h = h
parse (_ ∷ c) (e , h) = e , parse c h

select : (cs : Cover) → At c cs → Fits c σ → Holds (formula cs) σ
select [] ()
select (a ∷ cs) i p with view i
... | inl refl = inl (emit a p)
... | inr j = inr (select cs j p)

locate-clause : (cs : Cover) → Holds (formula cs) σ → Satisfies cs σ
locate-clause [] ()
locate-clause (a ∷ cs) (inl h) = first (parse a h)
locate-clause (a ∷ cs) (inr h) = later (locate-clause cs h)

-- Both implications quantify over arbitrary dimensions. In
-- particular a surviving free coordinate need not be an endpoint.
expand : (φ : Face I) → Holds φ σ → Holds (formula (clauses φ)) σ
expand φ h with include φ h
... | c , i , p = select (clauses φ) i p

contract : (φ : Face I) → Holds (formula (clauses φ)) σ → Holds φ σ
contract φ h = recover φ (locate-clause (clauses φ) h)

impossible : (φ : Face I) → clauses φ ≡ [] → ¬ Holds φ σ
impossible φ e h with include φ h
... | c , i , _ = absent (subst (At c) e i)
  where
    absent : At c [] → ⊥
    absent ()

-- Thus a filter that drops guards with no clauses is exact.
empty-if : ∀ φ → ((σ : I → Dim I) → ¬ Holds φ σ) → clauses φ ≡ []
empty-if φ n = none (clauses φ) (λ {c} i → n (point c) (recover φ (c , i , live φ i)))
  where
    none : (cs : Cover) → (∀ {c} → At c cs → ⊥) → cs ≡ []
    none [] _ = refl
    none (c ∷ cs) absent = abort (absent here)

module Specialize (Δ : Set) where
  private Xs = I +ᵈ Δ
  -- Preserve all ambient variables and all unbound formal ones.
  restrict : Clause → Xs → Dim Xs
  restrict c (free z) = var (free z)
  restrict c (bound x) = act-dim (var ∘ bound) (point c x)

  fixes : ∀ (c : Clause) (α : Xs → Dim V) → Fits c (α ∘ bound) →
      ∀ z → (α · restrict c) z ≡ α z
  fixes c α h (free _) = refl
  fixes c α h (bound x) = trans (act-assoc α (var ∘ bound) (point c x)) (factor c h x)
