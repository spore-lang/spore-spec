{-# OPTIONS --safe --without-K #-}

-- Residual applications in a family B(x). A dependent function
-- produces B(t). A term local to the fibre at a particular vertex
-- can instead take an argument of another sort. Its result type
-- need agree with B(t) only after specializing the current face.
module Cartesian.BoundaryTerms where

open import Foundation
open import Cartesian.Faces using (Dim; act-dim; _·_)
open import Cartesian.Uniform using (World; _⇒_; env; ren)
open import Cartesian.Decision using (Decide; choice?)
open import Cartesian.SideTerms using (Symbols; module Syntax; inject)

record Heads (K : Symbols) (T : Symbols.Sort K) : Set₁ where
  open Symbols K
  field
    Dependent Fixed : Set
    input : Fixed → Sort
    index : Fixed → Vertex T
    dep? : Decide Dependent
    fixed? : Decide Fixed

module Terms {K T} (H : Heads K T) where
  open Syntax K
  open Heads H public
  private
    variable
      X Y Z : Set

  Head = Dependent ⊎ Fixed

  domain : Head → Sort
  domain (inl _) = T
  domain (inr f) = input f
  Args : Set → Head → Set
  Args X f = Normal X (domain f)
  Expr : Set → Set
  Expr X = Σ Head (Args X)

  tag : Expr X → Normal X T
  tag (inl _ , a) = a
  tag (inr f , _) = atom (index f)

  private
    head? : Decide Head
    head? = choice? dep? fixed?

  equal : Decide X → Decide (Expr X)
  equal dx (f , a) (g , b) with head? f g
  ... | no n = no λ p → n (cong fst p)
  ... | yes refl with compare dx a b
  ...   | yes p = yes (cong (f ,_) p)
  ...   | no n = no λ p → n (inject {D = Args _} head? p)

  replace : (X → Dim Y) → Expr X → Expr Y
  replace σ (f , a) = f , sub σ a

  type-of : (σ : X → Dim Y) (e : Expr X) → tag (replace σ e) ≡ sub σ (tag e)
  type-of σ (inl _ , _) = refl
  type-of σ (inr _ , _) = refl

  moves : ∀ {w v : World X} (f : w ⇒ v) (a : Expr X) →
    replace (ren f) (replace (env w) a) ≡ replace (env v) a
  moves f (h , a) = cong (h ,_) (move-term f a)

  compose : (ρ : Y → Dim Z) (σ : X → Dim Y) (a : Expr X) →
    replace ρ (replace σ a) ≡ replace (ρ · σ) a
  compose ρ σ (f , a) = cong (f ,_) (comp ρ σ a)

  -- Both tests are on specialized syntax. They do not consult the
  -- interpretation of a value, or an Id or Path between values.
  Matches : Normal X T → Expr X → Expr X → World X → Set
  Matches a b c w = Same (tag b) a w × (replace (env w) b ≡ replace (env w) c)

  stay : (a : Normal X T) (b c : Expr X) → ∀ {w v} → w ⇒ v → Matches a b c w → Matches a b c v
  stay a b c f (p , q) = stable (tag b) a f p ,
    trans (sym (moves f b)) (trans (cong (replace (ren f)) q) (moves f c))
