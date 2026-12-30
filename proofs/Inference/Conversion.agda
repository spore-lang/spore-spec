{-# OPTIONS --safe --without-K #-}

-- Definitional equality of first-order expressions. The equations
-- below do not refer to the normalizer or to equality of inhabitants.
module Inference.Conversion where

open import Foundation
open import Evidence.Decision using (nat?)
open import Inference.Telescope nat? using
  (Code; ref; _∙_; Program; program; use; empty; Choice; miss; hit; lookup; inj; codes; _⊛_)

-- A read-only observation at an occurrence. Conversion ignores this
-- metadata. In particular it never consults the reported reduction.
record Call : Set where
  constructor invoke
  field
    callee : ℕ
    inputs operands domains : List Code
    specialized : Code
    reduced : Choice Code
open Call public

-- A resolved transparent application retains its global position,
-- declaration, specialized type and arguments in de Bruijn order.
-- Rigid application covers nominal heads, including Id and its indices.
infixl 7 _·_
data Term : Set where
  name : ℕ → Term
  _·_ : Term → Term → Term
  delta : Call → Program → Term → List Term → Term

embed : Code → Term
embed (ref n) = name n
embed (x ∙ y) = embed x · embed y

-- The tag at the head of an empty value is disjoint from the nominal
-- List head. Its argument is the entire specialized list type.
blank : Code → Code
blank t = ref 0 ∙ t

infix 3 _≈_ _≈⋆_
mutual
  data _≈_ : Term → Term → Set where
    same : ∀ {x} → x ≈ x
    reverse : ∀ {x y} → x ≈ y → y ≈ x
    chain : ∀ {x y z} → x ≈ y → y ≈ z → x ≈ z
    rigid : ∀ {x y u v} → x ≈ y → u ≈ v → x · u ≈ y · v
    under : ∀ {k b x y xs ys} → x ≈ y → xs ≈⋆ ys → delta k b x xs ≈ delta k b y ys
    project : ∀ {k f i t xs x} → lookup i xs ≡ hit x → delta k (program f (use i)) t xs ≈ x
    construct : ∀ {k f t xs} → delta k (program f empty) t xs ≈ name 0 · t

  data _≈⋆_ : List Term → List Term → Set where
    done : [] ≈⋆ []
    next : ∀ {x y xs ys} → x ≈ y → xs ≈⋆ ys → (x ∷ xs) ≈⋆ (y ∷ ys)

-- No fuel. A miss can only come from an out-of-scope projection.
mutual
  normal : Term → Choice Code
  normal (name i) = hit (ref i)
  normal (x · y) = normal x ⊛ normal y
  normal (delta k (program f (use i)) t xs) = select i xs
  normal (delta k (program f empty) t xs) = hit (ref 0) ⊛ normal t

  select : ℕ → List Term → Choice Code
  select _ [] = miss
  select zero (x ∷ _) = normal x
  select (suc i) (_ ∷ xs) = select i xs

selected : ∀ i xs {x} → lookup i xs ≡ hit x → select i xs ≡ normal x
selected _ [] ()
selected zero (x ∷ _) e = cong normal (inj e)
selected (suc i) (_ ∷ xs) = selected i xs

mutual
  sound : ∀ {x y} → x ≈ y → normal x ≡ normal y
  sound same = refl
  sound (reverse p) = sym (sound p)
  sound (chain p q) = trans (sound p) (sound q)
  sound (rigid p q) = cong₂ _⊛_ (sound p) (sound q)
  sound (under {b = program f empty} p ps) = cong (hit (ref 0) ⊛_) (sound p)
  sound (under {b = program f (use i)} p ps) = same-position i ps
  sound (project {i = i} {xs = xs} e) = selected i xs e
  sound construct = refl

  same-position : ∀ i {xs ys} → xs ≈⋆ ys → select i xs ≡ select i ys
  same-position _ done = refl
  same-position zero (next p ps) = sound p
  same-position (suc i) (next p ps) = same-position i ps

read-embed : ∀ t → normal (embed t) ≡ hit t
read-embed (ref i) = refl
read-embed (x ∙ y) = cong₂ _⊛_ (read-embed x) (read-embed y)

private
  pair : ∀ u v {x y c} → (∀ {a} → u ≡ hit a → x ≈ embed a) →
    (∀ {b} → v ≡ hit b → y ≈ embed b) → u ⊛ v ≡ hit c → x · y ≈ embed c
  pair miss _ _ _ ()
  pair (hit _) miss _ _ ()
  pair (hit a) (hit b) {x} {y} p q e =
    subst (λ t → x · y ≈ embed t) (inj e) (rigid (p refl) (q refl))

mutual
  reduces : ∀ x {c} → normal x ≡ hit c → x ≈ embed c
  reduces (name i) e = subst (λ t → name i ≈ embed t) (inj e) same
  reduces (x · y) = pair (normal x) (normal y) (reduces x) (reduces y)
  reduces (delta k (program f empty) t xs) e = chain construct
    (pair (hit (ref 0)) (normal t) (reduces (name 0)) (reduces t) e)
  reduces (delta k (program f (use i)) t xs) e with pick i xs e
  ... | x , p , q = chain (project p) q

  pick : ∀ i xs {c} → select i xs ≡ hit c → Σ Term λ x → (lookup i xs ≡ hit x) × (x ≈ embed c)
  pick _ [] ()
  pick zero (x ∷ _) p = x , refl , reduces x p
  pick (suc i) (_ ∷ xs) = pick i xs

-- A typing derivation supplies definedness of each normal form.
-- In particular we never equate two misses.
module Compare {x y a b} (p : normal x ≡ hit a) (q : normal y ≡ hit b) where
  reflects : x ≈ y → a ≡ b
  reflects h = inj (trans (sym p) (trans (sound h) q))

  complete : a ≡ b → x ≈ y
  complete e = chain (reduces x p) (reverse (reduces y (trans q (cong hit (sym e)))))

  decide : Dec (x ≈ y)
  decide with codes a b
  ... | yes e = yes (complete e)
  ... | no bad = no (bad ∘ reflects)

-- The same action on normal codes is used for caller assignments.
map-code : (ℕ → Code) → Code → Code
map-code ρ (ref i) = ρ i
map-code ρ (x ∙ y) = map-code ρ x ∙ map-code ρ y

-- Substitution can expose additional reductions. It preserves positive
-- decisions, while a negative decision need not survive identification.
module Substitute (σ : ℕ → Term) (fixed : σ 0 ≡ name 0) where
  mutual
    act : Term → Term
    act (name i) = σ i
    act (x · y) = act x · act y
    act (delta k b t xs) = delta k b (act t) (many xs)

    many : List Term → List Term
    many [] = []
    many (x ∷ xs) = act x ∷ many xs

  at-index : ∀ i xs {x} → lookup i xs ≡ hit x → lookup i (many xs) ≡ hit (act x)
  at-index _ [] ()
  at-index zero (x ∷ _) p = cong (hit ∘ act) (inj p)
  at-index (suc i) (_ ∷ xs) = at-index i xs

  mutual
    stable : ∀ {x y} → x ≈ y → act x ≈ act y
    stable same = same
    stable (reverse p) = reverse (stable p)
    stable (chain p q) = chain (stable p) (stable q)
    stable (rigid p q) = rigid (stable p) (stable q)
    stable (under p ps) = under (stable p) (all ps)
    stable (project {i = i} {xs = xs} e) = project (at-index i xs e)
    stable (construct {t = t}) = chain construct (rigid (subst (name 0 ≈_) (sym fixed) same) same)

    all : ∀ {xs ys} → xs ≈⋆ ys → many xs ≈⋆ many ys
    all done = done
    all (next q qs) = next (stable q) (all qs)

  -- If every replacement has a normal form, so does the result of
  -- substituting into any normalizing open expression. Replacements
  -- can themselves be unreduced calls.
  module Total (ρ : ℕ → Code) (normalizes : ∀ i → normal (σ i) ≡ hit (ρ i)) where
    on-code = map-code ρ

    private
      embedded : ∀ t → normal (act (embed t)) ≡ hit (on-code t)
      embedded (ref i) = normalizes i
      embedded (a ∙ b) = cong₂ _⊛_ (embedded a) (embedded b)

    commutes : ∀ x {t} → normal x ≡ hit t → normal (act x) ≡ hit (on-code t)
    commutes x {t} p = trans (sound (stable (reduces x p))) (embedded t)

    module After {x y a b} (p : normal x ≡ hit a) (q : normal y ≡ hit b) where
      open Compare {act x} {act y} (commutes x p) (commutes y q) public

      -- Negative answers transport only with a separation premise.
      reflects-back : (on-code a ≡ on-code b → a ≡ b) → act x ≈ act y → x ≈ y
      reflects-back injective e = Compare.complete {x} {y} p q (injective (reflects e))

      apart : (on-code a ≡ on-code b → a ≡ b) → ¬ (x ≈ y) → ¬ (act x ≈ act y)
      apart injective bad = bad ∘ reflects-back injective
