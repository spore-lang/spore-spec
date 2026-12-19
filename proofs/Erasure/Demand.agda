{-# OPTIONS --safe --without-K #-}

open import Foundation

-- Positions can be parameters, fields, captures, call results or the
-- separate obligation to execute a computation. Edges point from a demand
-- to each of its prerequisites. No total ordering on positions is needed.
module Erasure.Demand (V : Set) (root : V → Set) (edge : V → V → Set)
                      (nodes : List V) (enumerates : (x : V) → At x nodes) where

private
  variable
    x y z : V
    xs : List V

-- Floyd-Warshall as a finite logical relation. The list bounds permissible
-- intermediate vertices, not path length. Duplicate vertices are harmless.
Path : List V → V → V → Set
Path [] x y = (x ≡ y) ⊎ edge x y
Path (z ∷ zs) x y = Path zs x y ⊎ (Path zs x z × Path zs z y)

stay : (xs : List V) → Path xs x x
stay [] = inl refl
stay (_ ∷ xs) = inl (stay xs)

direct : (xs : List V) → edge x y → Path xs x y
direct [] e = inr e
direct (_ ∷ xs) e = inl (direct xs e)

arrive : Path (z ∷ xs) x z → Path xs x z
arrive (inl p) = p
arrive (inr (p , _)) = p

depart : Path (z ∷ xs) z y → Path xs z y
depart (inl q) = q
depart (inr (_ , q)) = q

join : (xs : List V) → At z xs → Path xs x z → Path xs z y → Path xs x y
join (_ ∷ xs) here p q = inr (arrive p , depart q)
join (_ ∷ xs) (there k) (inl p) (inl q) = inl (join xs k p q)
join (_ ∷ xs) (there k) (inr (p , r)) (inl q) = inr (p , join xs k r q)
join (_ ∷ xs) (there k) (inl p) (inr (r , q)) = inr (join xs k p r , q)
join (_ ∷ xs) (there k) (inr (p , _)) (inr (_ , q)) = inr (p , q)

record Closed (D : V → Set) : Set where
  field
    seeds : ∀ {x} → root x → D x
    follow : ∀ {x y} → D x → edge x y → D y

Need : V → Set
Need v = Σ V λ seed → root seed × Path nodes seed v

solves : Closed Need
Closed.seeds solves {x} e = x , e , stay nodes
Closed.follow solves {x} (r , seed , path) e =
  r , seed , join nodes (enumerates x) path (direct nodes e)

propagate : ∀ {D} → Closed D → (xs : List V) → D x → Path xs x y → D y
propagate d [] need (inl refl) = need
propagate d [] need (inr e) = Closed.follow d need e
propagate d (_ ∷ xs) need (inl p) = propagate d xs need p
propagate d (_ ∷ xs) need (inr (p , q)) = propagate d xs (propagate d xs need p) q

least : ∀ {D} → Closed D → Need x → D x
least d (_ , s , p) = propagate d nodes (Closed.seeds d s) p

unread : ¬ Need y → edge x y → ¬ Need x
unread drop e demanded = drop (Closed.follow solves demanded e)

-- Decision procedure, including cycles with no path from an export.
module Solve (eq? : (x y : V) → Dec (x ≡ y)) (root? : (x : V) → Dec (root x))
             (edge? : (x y : V) → Dec (edge x y)) where
  either : ∀ {P Q : Set} → Dec P → Dec Q → Dec (P ⊎ Q)
  either (yes p) _ = yes (inl p)
  either _ (yes q) = yes (inr q)
  either (no p) (no q) = no λ { (inl x) → p x ; (inr y) → q y }

  both : ∀ {P Q : Set} → Dec P → Dec Q → Dec (P × Q)
  both (yes p) (yes q) = yes (p , q)
  both (no p) _ = no (p ∘ fst)
  both _ (no q) = no (q ∘ snd)

  path? : (xs : List V) (x y : V) → Dec (Path xs x y)
  path? [] x y = either (eq? x y) (edge? x y)
  path? (v ∷ vs) x y = either (path? vs x y) (both (path? vs x v) (path? vs v y))

  find : (P : V → Set) → ((v : V) → Dec (P v)) → (xs : List V) →
         (Σ V P) ⊎ ((v : V) → At v xs → ¬ P v)
  find P decide [] = inr (λ v ())
  find P decide (x ∷ xs) with decide x
  ... | yes p = inl (x , p)
  ... | no absent with find P decide xs
  ...   | inl found = inl found
  ...   | inr missing = inr λ { .x here → absent ; y (there i) → missing y i }

  need? : (v : V) → Dec (Need v)
  need? v with find (λ x → root x × Path nodes x v)
                    (λ x → both (root? x) (path? nodes x v)) nodes
  ... | inl witness = yes witness
  ... | inr absent = no λ { (x , p) → absent x (enumerates x) p }
