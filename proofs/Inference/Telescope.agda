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
