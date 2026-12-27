{-# OPTIONS --safe --without-K #-}

open import Foundation

-- The only equality decision required is for formal coordinate names.
-- Ambient dimensions can be neutral, repeated or identified.
module Cartesian.Cover (X : Set) (eq : (x y : X) → Dec (x ≡ y)) where

open import Cartesian.Faces
open import Cartesian.Decision using (end?; and?; holds?)

private
  variable
    V W A : Set
    x : X
    b : Bool

Clause = List (X × Bool)
Cover = List Clause

private
  variable
    a c : Clause
    cs ds : Cover

Fits : Clause → (X → Dim V) → Set
Fits [] σ = ⊤
Fits ((x , b) ∷ c) σ = (σ x ≡ end b) × Fits c σ

Satisfies : Cover → (X → Dim V) → Set
Satisfies cs σ = Σ Clause (λ c → At c cs × Fits c σ)

-- DNF products first collect all intersections. A conflicting
-- assignment is harmless and will be discarded by consistent?.
intersections : Cover → Cover → Cover
intersections [] ds = []
intersections (c ∷ cs) ds = map (c ++_) ds ++ intersections cs ds

cover : Face X → Cover
cover (const true) = [] ∷ []
cover (const false) = []
cover (at x b) = ((x , b) ∷ []) ∷ []
cover (meet φ ψ) = intersections (cover φ) (cover ψ)
cover (join φ ψ) = cover φ ++ cover ψ

before : ∀ {a : A} {xs ys} → At a xs → At a (xs ++ ys)
before here = here
before (there i) = there (before i)

after : ∀ {a : A} {ys} (xs : List A) → At a ys → At a (xs ++ ys)
after [] i = i
after (_ ∷ xs) i = there (after xs i)

-- Split membership while its list index is still free. This
-- keeps the cover solver computational in Cubical Agda as well.
private
  Case : A → List A → Set
  Case a [] = ⊥
  Case a (b ∷ bs) = (a ≡ b) ⊎ At a bs

  view : ∀ {a : A} {xs} → At a xs → Case a xs
  view here = inl refl
  view (there i) = inr i

locate : ∀ {a : A} (xs : List A) {ys} → At a (xs ++ ys) → At a xs ⊎ At a ys
locate [] i = inr i
locate (_ ∷ xs) i with view i
... | inl refl = inl here
... | inr k with locate xs k
...   | inl j = inl (there j)
...   | inr j = inr j

prefix : At c cs → At (a ++ c) (map (a ++_) cs)
prefix here = here
prefix (there i) = there (prefix i)

unprefix : (a : Clause) {cs : Cover} → At c (map (a ++_) cs) →
           Σ Clause (λ d → At d cs × (c ≡ a ++ d))
unprefix a {[]} ()
unprefix a {d ∷ ds} i with view i
... | inl e = d , here , e
... | inr k with unprefix a k
...   | t , j , e = t , there j , e

together : At a cs → At c ds → At (a ++ c) (intersections cs ds)
together here j = before (prefix j)
together {ds = ds} (there {y = h} i) j = after (map (h ++_) ds) (together i j)

separate : (cs ds : Cover) → At c (intersections cs ds) →
           Σ Clause λ a → Σ Clause λ b → At a cs × At b ds × (c ≡ a ++ b)
separate [] ds ()
separate (h ∷ cs) ds i with locate (map (h ++_) ds) i
... | inl k with unprefix h k
...   | b , j , e = h , b , here , j , e
separate (h ∷ cs) ds i | inr k with separate cs ds k
... | a , b , u , v , e = a , b , there u , v , e

append : {σ : X → Dim V} → Fits a σ → Fits c σ → Fits (a ++ c) σ
append {a = []} _ q = q
append {a = _ ∷ _} (e , p) q = e , append p q

split : (a : Clause) {σ : X → Dim V} → Fits (a ++ c) σ → Fits a σ × Fits c σ
split [] p = tt , p
split (_ ∷ a) (e , p) with split a p
... | l , r = (e , l) , r

normalize : (φ : Face X) (σ : X → Dim V) → Holds φ σ → Satisfies (cover φ) σ
normalize (const true) σ h = [] , here , tt
normalize (const false) σ ()
normalize (at x b) σ e = ((x , b) ∷ []) , here , e , tt
normalize (meet φ ψ) σ (p , q) with normalize φ σ p | normalize ψ σ q
... | a , i , u | c , j , v = (a ++ c) , together i j , append u v
normalize (join φ ψ) σ (inl h) with normalize φ σ h
... | a , i , u = a , before i , u
normalize (join φ ψ) σ (inr h) with normalize ψ σ h
... | c , j , v = c , after (cover φ) j , v

restore : (φ : Face X) (σ : X → Dim V) → Satisfies (cover φ) σ → Holds φ σ
restore (const true) σ _ = tt
restore (const false) σ (_ , () , _)
restore (at x b) σ (c , i , h) with view i
... | inl refl = fst h
... | inr ()
restore (meet φ ψ) σ (c , i , h) with separate (cover φ) (cover ψ) i
... | a , b , k , l , refl with split a h
...   | p , q = restore φ σ (a , k , p) , restore ψ σ (b , l , q)
restore (join φ ψ) σ (c , i , h) with locate (cover φ) i
... | inl k = inl (restore φ σ (c , k , h))
... | inr k = inr (restore ψ σ (c , k , h))

-- A generic point assigns an endpoint exactly where the clause does,
-- leaving all other variables fresh. Every satisfying assignment factors
-- through it. This is why each clause needs only one corner check.
point : Clause → X → Dim X
point [] x = var x
point ((y , b) ∷ c) x with eq x y
... | yes _ = end b
... | no _ = point c x

factor : (c : Clause) {σ : X → Dim V} → Fits c σ → (x : X) → (σ · point c) x ≡ σ x
factor [] _ x = refl
factor ((y , b) ∷ c) (p , h) x with eq x y
... | yes refl = sym p
... | no _ = factor c h x

private
  lookup : (a : Clause) {ρ : X → Dim V} {k : X × Bool} →
           Fits a ρ → At k a → ρ (fst k) ≡ end (snd k)
  lookup [] _ ()
  lookup (_ ∷ a) (p , h) i with view i
  ... | inl refl = p
  ... | inr k = lookup a h k

force : (c : Clause) {σ : X → Dim V} → Fits c σ → At (x , b) c → point c x ≡ end b
force [] _ ()
force {x = x} ((y , d) ∷ c) (p , h) i with eq x y
-- Both sides are endpoints, so any renaming into X preserves them.
... | yes refl = cong (act-dim (λ _ → var x)) (trans (sym p) (lookup ((x , d) ∷ c) (p , h) i))
... | no n with view i
...   | inl e = abort (n (cong fst e))
...   | inr k = force c h k

generic : (c : Clause) {σ : X → Dim V} → Fits c σ → Fits c (point c)
generic c p = build c id
  where
    build : (a : Clause) → (∀ {k} → At k a → At k c) → Fits a (point c)
    build [] incl = tt
    build ((x , b) ∷ a) incl = force c p (incl here) , build a (λ h → incl (there h))

fits? : (c : Clause) (σ : X → Dim V) → Dec (Fits c σ)
fits? [] σ = yes tt
fits? ((x , b) ∷ c) σ = and? (end? (σ x) b) (fits? c σ)

consistent? : (c : Clause) → Dec (Fits c (point c))
consistent? c = fits? c (point c)

post : (φ : Face X) {σ : X → Dim V} (τ : V → Dim W) → Holds φ σ → Holds φ (τ · σ)
post (const true) τ h = tt
post (const false) τ ()
post (at x b) τ p = cong (act-dim τ) p
post (meet p q) τ (u , v) = post p τ u , post q τ v
post (join p q) τ (inl h) = inl (post p τ h)
post (join p q) τ (inr h) = inr (post q τ h)

pointwise : (φ : Face X) {σ τ : X → Dim V} → (∀ x → σ x ≡ τ x) → Holds φ σ → Holds φ τ
pointwise (const true) e h = tt
pointwise (const false) e ()
pointwise (at x b) e h = trans (sym (e x)) h
pointwise (meet p q) e (u , v) = pointwise p e u , pointwise q e v
pointwise (join p q) e (inl h) = inl (pointwise p e h)
pointwise (join p q) e (inr h) = inr (pointwise q e h)

-- Subsumption used by insertion into an irredundant cover. If the
-- generic point of c fits a, every instance of c already fits a.
absorb : (a c : Clause) → Fits a (point c) →
         {σ : X → Dim V} → Fits c σ → Fits a σ
absorb [] c ok h = tt
absorb ((x , b) ∷ a) c (eq , rest) {σ} h =
  trans (sym (factor c h x)) (cong (act-dim σ) eq) , absorb a c rest h

Generic : Cover → Face X → Set
Generic cs φ = ∀ c → At c cs → Fits c (point c) → Holds φ (point c)

Failure : Cover → Face X → Set
Failure cs φ = Σ Clause (λ c → At c cs × Fits c (point c) × (¬ Holds φ (point c)))

private
  add : ∀ {c cs φ} → (Fits c (point c) → Holds φ (point c)) → Generic cs φ → Generic (c ∷ cs) φ
  add f g a i with view i
  ... | inl refl = f
  ... | inr k = g a k

verify : (cs : Cover) (φ : Face X) → Generic cs φ ⊎ Failure cs φ
verify [] φ = inl (λ c ())
verify (c ∷ cs) φ with verify cs φ
... | inr (u , i , p , n) = inr (u , there i , p , n)
... | inl ih with consistent? c | holds? φ (point c)
...   | yes p | no n = inr (c , here , p , n)
...   | no n | _ = inl (add (abort ∘ n) ih)
...   | yes _ | yes p = inl (add (λ _ → p) ih)

-- Quantification over ALL ambient worlds is large. A failing world is
-- small and explicit. The two alternatives have different universes.
Entails : Face X → Face X → Set₁
Entails p q = {V : Set} → (σ : X → Dim V) → Holds p σ → Holds q σ

Counter : Face X → Face X → Set
Counter p q = Σ (X → Dim X) (λ σ → Holds p σ × (¬ Holds q σ))

decide : (p q : Face X) → Entails p q ⊎ Counter p q
decide p q with verify (cover p) q
... | inr (c , i , h , n) = inr (point c , restore p (point c) (c , i , h) , n)
... | inl ok = inl promote
  where
    promote : Entails p q
    promote σ e with normalize p σ e
    ... | c , i , h =
      pointwise q (factor c h) (post q σ (ok c i (generic c h)))

disjoint : (p q : Face X) →
           (∀ {V : Set} (σ : X → Dim V) → Holds p σ → Holds q σ → ⊥)
           ⊎ (Σ (X → Dim X) (λ σ → Holds p σ × Holds q σ))
disjoint p q with decide (meet p q) (const false)
... | inl none = inl (λ σ a b → none σ (a , b))
... | inr (σ , h , _) = inr (σ , h)


-- A conversion checker need inspect one generic sequent per inhabited
-- intersection. Conversion itself must be stable under substitution, as
-- is the kernel judgment used in Cartesian.Extension.Corner.
module Intersections {ℓ} (P : {V : Set} → (X → Dim V) → Set ℓ)
                     (stable : ∀ {V W} {σ : X → Dim V} (τ : V → Dim W) → P σ → P (τ · σ))
                     (rename : ∀ {V} {σ τ : X → Dim V} → (∀ x → σ x ≡ τ x) → P σ → P τ)
                     (p q : Face X) where
  Checked = (c : Clause) → At c (cover (meet p q)) → Fits c (point c) → P (point c)

  sound : Checked → ∀ {V : Set} (σ : X → Dim V) → Holds p σ → Holds q σ → P σ
  sound ok σ u v with normalize (meet p q) σ (u , v)
  ... | c , i , h = rename (factor c h) (stable σ (ok c i (generic c h)))

  complete : (∀ {V : Set} (σ : X → Dim V) → Holds p σ → Holds q σ → P σ) → Checked
  complete all c i h with restore (meet p q) (point c) (c , i , h)
  ... | a , b = all (point c) a b
