{-# OPTIONS --safe --without-K #-}

-- Recover the spine in declaration order, separately from constraint
-- collection order. This is the interface to dependent application.
open import Foundation
open import Cartesian.Decision using (Decide)

module Inference.Telescope {Name : Set} (names : Decide Name) where

open import Inference.Call names public

-- A return variable counts back across both groups of binders.
data Body : Set where
  empty : Body
  use : ℕ → Body

record Program : Set where
  constructor program
  field
    signature : Declaration
    returns : Body
open Program public

data Binder : Set where
  generic ordinary : Pattern → Binder

domain : Binder → Pattern
domain (generic p) = p
domain (ordinary p) = p

record Prefix : Set where
  constructor prefix
  field
    static values : List Code
open Prefix public

snoc : Prefix → Binder → Code → Prefix
snoc (prefix us xs) (generic _) v = prefix (us ++ (v ∷ [])) xs
snoc (prefix us xs) (ordinary _) v = prefix us (xs ++ (v ∷ []))

telescope : Declaration → List Binder
telescope f = map generic (implicit f) ++ map ordinary (slots f)

-- A reference to an earlier binder remains valid when extending the
-- telescope. Generic and ordinary arguments use separate source indices.
module Extension where
  read : Prefix → Pattern → Choice Code
  read ρ = inst (static ρ) (values ρ)

  -- Extending a prefix keeps every successful old lookup.
  keep : ∀ i (xs : List Code) v {x} → lookup i xs ≡ hit x → lookup i (xs ++ v ∷ []) ≡ hit x
  keep i [] v ()
  keep zero (x ∷ xs) v e = e
  keep (suc i) (x ∷ xs) v e = keep i xs v e

  Keeps : Choice Code → Choice Code → Set
  Keeps a b = ∀ {x} → a ≡ hit x → b ≡ hit x

  both : ∀ a b {a′ b′} → Keeps a a′ → Keeps b b′ → Keeps (a ⊛ b) (a′ ⊛ b′)
  both (hit x) (hit y) f g e = trans (cong₂ _⊛_ (f refl) (g refl)) e
  both (hit _) miss f g ()
  both miss _ f g ()

  grow : ∀ ρ b v p {x} → read ρ p ≡ hit x → read (snoc ρ b v) p ≡ hit x
  grow ρ b v (rigid _) e = e
  grow ρ (generic _) v (meta i) e = keep i (static ρ) v e
  grow ρ (ordinary _) v (meta i) e = e
  grow ρ (generic _) v (prior i) e = e
  grow ρ (ordinary _) v (prior i) e = keep i (values ρ) v e
  grow ρ b v (p ∗ q) = both (read ρ p) (read ρ q) (grow ρ b v p) (grow ρ b v q)

  size : Prefix → ℕ × ℕ
  size ρ = length (static ρ) , length (values ρ)

  bump : Binder → ℕ × ℕ → ℕ × ℕ
  bump (generic _) (i , j) = suc i , j
  bump (ordinary _) (i , j) = i , suc j

  name : Binder → ℕ × ℕ → Pattern
  name (generic _) (i , j) = meta i
  name (ordinary _) (i , j) = prior j

  last-slot : ∀ (xs : List Code) v → lookup (length xs) (xs ++ v ∷ []) ≡ hit v
  last-slot [] v = refl
  last-slot (_ ∷ xs) v = last-slot xs v

  new-slot : ∀ ρ b v → read (snoc ρ b v) (name b (size ρ)) ≡ hit v
  new-slot ρ (generic _) v = last-slot (static ρ) v
  new-slot ρ (ordinary _) v = last-slot (values ρ) v

  longer : ∀ (xs : List Code) v → length (xs ++ v ∷ []) ≡ suc (length xs)
  longer [] v = refl
  longer (_ ∷ xs) v = cong suc (longer xs v)

  count : ∀ ρ b v → size (snoc ρ b v) ≡ bump b (size ρ)
  count ρ (generic _) v = cong (_, length (values ρ)) (longer (static ρ) v)
  count ρ (ordinary _) v = cong (length (static ρ) ,_) (longer (values ρ) v)

reverse-onto : ∀ {X : Set} → List X → List X → List X
reverse-onto [] ys = ys
reverse-onto (x ∷ xs) ys = reverse-onto xs (x ∷ ys)

private
  twice : ∀ {X : Set} (xs ys zs : List X) →
    reverse-onto (reverse-onto xs ys) zs ≡ reverse-onto ys (xs ++ zs)
  twice [] ys zs = refl
  twice (x ∷ xs) ys zs = twice xs (x ∷ ys) zs

forward : ∀ {X : Set} (gs xs : List X) →
  reverse-onto (reverse-onto xs (reverse-onto gs [])) [] ≡ gs ++ xs
forward gs xs = trans (twice xs (reverse-onto gs []) [])
  (trans (cong (reverse-onto (reverse-onto gs [])) (++-unit xs)) (twice gs [] xs))

stack-of : Prefix → List Code
stack-of ρ = reverse-onto (values ρ) (reverse-onto (static ρ) [])

module Over (infer : Code → Choice Code) where
  open In infer

  Has : Prefix → Binder → Code → Set
  Has ρ b v = Witness (infer v) × (inst (static ρ) (values ρ) (domain b) ≡ infer v)

  -- The final prefix is an index, so it includes the exact values
  -- supplied to the call, not just values with the same classifiers.
  Feed : Prefix → List Binder → Prefix → Set
  Feed ρ [] τ = ρ ≡ τ
  Feed ρ (b ∷ bs) τ = Σ Code λ v → Has ρ b v × Feed (snoc ρ b v) bs τ

  -- Read the classifier of each actual only through its evidence. Has
  -- identifies this classifier with the instantiated binder domain.
  domains : ∀ {ρ τ} bs → Feed ρ bs τ → List Code
  domains [] _ = []
  domains (_ ∷ bs) (v , (h , _) , ds) = extract (infer v) h ∷ domains bs ds

  stack : ∀ {ρ τ} bs → Feed ρ bs τ → List Code → List Code
  stack [] _ vs = vs
  stack (_ ∷ bs) (v , _ , ds) vs = stack bs ds (v ∷ vs)

  arguments-of : ∀ {ρ τ} bs → Feed ρ bs τ → List Code
  arguments-of [] _ = []
  arguments-of (_ ∷ bs) (v , _ , ds) = v ∷ arguments-of bs ds

  -- The application tree retains arguments in source order, while
  -- variable lookup in the body counts back from the last binder.
  private
    last-first : ∀ (xs : List Code) v ys →
      reverse-onto (xs ++ v ∷ []) ys ≡ v ∷ reverse-onto xs ys
    last-first [] v ys = refl
    last-first (x ∷ xs) v ys = last-first xs v (x ∷ ys)

    reverse-stack : ∀ {ρ τ} bs (h : Feed ρ bs τ) zs →
      reverse-onto (stack bs h zs) [] ≡ reverse-onto zs (arguments-of bs h)
    reverse-stack [] h zs = refl
    reverse-stack (_ ∷ bs) (v , _ , ds) zs = reverse-stack bs ds (v ∷ zs)

    value-order : ∀ {ρ τ} ps (h : Feed ρ (map ordinary ps) τ) →
      stack (map ordinary ps) h (stack-of ρ) ≡ stack-of τ
    value-order [] e = cong stack-of e
    value-order {ρ} (p ∷ ps) (v , _ , ds) =
      trans (cong (stack (map ordinary ps) ds)
        (sym (last-first (values ρ) v (reverse-onto (static ρ) [])))) (value-order ps ds)

  ordered : ∀ {us τ} gs ps (h : Feed (prefix us []) (map generic gs ++ map ordinary ps) τ) →
    stack (map generic gs ++ map ordinary ps) h (reverse-onto us []) ≡ stack-of τ
  ordered [] ps = value-order ps
  ordered {us} (p ∷ gs) ps (v , _ , ds) =
    trans (cong (stack (map generic gs ++ map ordinary ps) ds) (sym (last-first us v [])))
      (ordered gs ps ds)

  source-order : ∀ {τ} gs ps (h : Feed (prefix [] []) (map generic gs ++ map ordinary ps) τ) →
    arguments-of (map generic gs ++ map ordinary ps) h ≡ static τ ++ values τ
  source-order {τ} gs ps h =
    trans (sym (reverse-stack _ h []))
      (trans (cong (λ vs → reverse-onto vs []) (ordered gs ps h))
        (forward (static τ) (values τ)))

  private
    ordinary-step : ∀ us xs ps vs → Fits us (operands xs ps vs) →
      Feed (prefix us xs) (map ordinary ps) (prefix us (xs ++ vs))
    ordinary-step us xs [] [] d = cong (prefix us) (sym (++-unit xs))
    ordinary-step us xs [] (_ ∷ _) ()
    ordinary-step us xs (_ ∷ _) [] ()
    ordinary-step us xs (p ∷ ps) (v ∷ vs) d with infer v in eq
    ... | miss = abort d
    ... | hit t = v , (subst Witness (sym eq) tt , trans (fst d) (sym eq)) , subst
      (λ ys → Feed (prefix us (xs ++ (v ∷ []))) (map ordinary ps) (prefix us ys))
      (++-assoc xs (v ∷ []) vs) (ordinary-step us (xs ++ (v ∷ [])) ps vs (snd d))

    implicit-step : ∀ us ps vs → Inputs us ps vs →
      ∀ bs τ → Feed (prefix (us ++ vs) []) bs τ →
      Feed (prefix us []) (map generic ps ++ bs) τ
    implicit-step us [] [] _ bs τ k =
      subst (λ ys → Feed (prefix ys []) bs τ) (++-unit us) k
    implicit-step us [] (_ ∷ _) ()
    implicit-step us (_ ∷ _) [] ()
    implicit-step us (p ∷ ps) (v ∷ vs) (w , e , d) bs τ k =
      v , (w , e) , implicit-step (us ++ (v ∷ [])) ps vs d bs τ
        (subst (λ ys → Feed (prefix ys []) bs τ) (sym (++-assoc us (v ∷ []) vs)) k)

  assemble : ∀ f a want (d : Apply.Derivation f a want) →
    Feed (prefix [] []) (telescope f) (prefix (fst d) (actuals a))
  assemble f a want (us , d) = implicit-step [] (implicit f) us (fst (snd d))
    (map ordinary (slots f)) _ (ordinary-step us [] (slots f) (actuals a) (Apply.arguments f a want d))

  output-type : ∀ f a want (d : Apply.Derivation f a want) →
    inst (fst d) (actuals a) (result f) ≡ hit (Apply.output f a want d)
  output-type f a want (us , d) = delivers _ (snd (snd d))
    where
      delivers : ∀ t (w : Witness t) → t ≡ hit (extract {A = Code} t w)
      delivers (hit t) w = refl
