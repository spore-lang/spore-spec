{-# OPTIONS --safe --without-K --two-level #-}

-- The direct readback and dependent motives share these kernel types.
-- A layout describes only data. A function field must be eliminated
-- before the result can enter this interface.
module Cartesian.ProgramData where

open import Foundation
open import Agda.Primitive using (SSet)
open import Data.Dickson using (Fin)
open import Inference.Program.Syntax
open import Inference.Program.Patterns using (free)
import Inference.Program.Rank as Rel
import Model as M
import Syntax as K

-- As in ExpressionCore, strict layouts allow recursion into the
-- two-level syntax. Instance search only recovers constructor shapes.
data Layout : Ty → SSet where
  instance
    ints : Layout int
    bits : Layout bool
    units : Layout unit
    lists : ∀ {a} → ⦃ _ : Layout a ⦄ → Layout (list a)
    sums : ∀ {a b} → ⦃ _ : Layout a ⦄ → ⦃ _ : Layout b ⦄ → Layout (sum a b)
    pairs : ∀ {a b} → ⦃ _ : Layout a ⦄ → ⦃ _ : Layout b ⦄ → Layout (product a b)

-- Both direct execution and selected branch results can be forced.
ground : ∀ {a} → Layout a → Ground a
ground ints = tt
ground bits = tt
ground units = tt
ground (lists ⦃ a ⦄) = ground a
ground (pairs ⦃ a ⦄ ⦃ b ⦄) = ground a , ground b
ground (sums ⦃ a ⦄ ⦃ b ⦄) = ground a , ground b

private
  variable
    a b : Ty
    m : ℕ

module Types (Δ : K.Ctx lzero) where
  ty : ∀ {a} → Layout a → K.Ty Δ lzero
  ty ints = K.Int
  ty bits = K.Bool
  ty units = K.Unit
  ty (lists ⦃ a ⦄) = K.List (ty a)
  ty (sums ⦃ a ⦄ ⦃ b ⦄) = K.Either (ty a) (ty b)
  ty (pairs ⦃ a ⦄ ⦃ b ⦄) = K.Σ (ty a) (K._[_] (ty b) K.wk)

module Values {m : ℕ} (Δ : K.Ctx lzero) where
  open Types Δ public
  open Language (Fin m)

  -- Read kernel data back into machine values after any substitution.
  private
    cells : List Value → Value
    cells [] = none
    cells (x ∷ xs) = pack item x (cells xs)

  encode : ∀ (A : Layout a) ρ → M.interpret (ty A) ρ → Value
  encode ints _ = lit
  encode bits _ = flag
  encode units _ _ = one
  encode (lists ⦃ A ⦄) ρ xs = cells (map (encode A ρ) xs)
  encode (sums ⦃ A ⦄) ρ (inl x) = wrap left (encode A ρ x)
  encode (sums ⦃ _ ⦄ ⦃ B ⦄) ρ (inr y) = wrap right (encode B ρ y)
  encode (pairs ⦃ A ⦄ ⦃ B ⦄) ρ (x , y) = pack tuple (encode A ρ x) (encode B ρ y)

  private
    Injective : ∀ {X : Set} → (X → Value) → Set
    Injective f = ∀ {x y} → f x ≡ f y → x ≡ y

    parts : ∀ {k h x y u v} → pack k x y ≡ pack h u v → (x ≡ u) × (y ≡ v)
    parts refl = refl , refl

    inside : ∀ {s t x y} → wrap s x ≡ wrap t y → x ≡ y
    inside refl = refl

    spine : ∀ {X : Set} (f : X → Value) → Injective f → Injective (cells ∘ map f)
    spine f inj {[]} {[]} _ = refl
    spine f inj {[]} {_ ∷ _} ()
    spine f inj {_ ∷ _} {[]} ()
    spine f inj {x ∷ xs} {y ∷ ys} p =
      cong₂ _∷_ (inj (fst (parts p))) (spine f inj (snd (parts p)))

  faithful : ∀ (A : Layout a) ρ → Injective (encode A ρ)
  faithful ints _ refl = refl
  faithful bits _ refl = refl
  faithful units _ _ = refl
  faithful (lists ⦃ A ⦄) ρ = spine (encode A ρ) (faithful A ρ)
  faithful sums ρ {inl _} {inr _} ()
  faithful sums ρ {inr _} {inl _} ()
  faithful (sums ⦃ A ⦄) ρ {inl _} {inl _} p = cong inl (faithful A ρ (inside p))
  faithful (sums ⦃ _ ⦄ ⦃ B ⦄) ρ {inr _} {inr _} p = cong inr (faithful B ρ (inside p))
  faithful (pairs ⦃ A ⦄ ⦃ B ⦄) ρ {x , u} {y , v} p =
    cong₂ _,_ (faithful A ρ (fst (parts p))) (faithful B ρ (snd (parts p)))

  module Checked (D : Program) where
    open Rel D

    private
      variable
        x y : Value

      Self : ∀ {X : Set} → (X → Value) → Rel → Set
      Self f P = ∀ x → P (f x) (f x)

      spine-self : ∀ {X} {P} {f : X → Value} → Self f P → Self (cells ∘ map f) (Spine P)
      spine-self h [] = empty′
      spine-self h (x ∷ xs) = cell′ (h x) (spine-self h xs)

    -- Every actual kernel assignment is a related machine input.
    assigned : ∀ (A : Layout a) ρ → Self (encode A ρ) (Related a)
    assigned ints _ = scalar
    assigned bits _ = scalar
    assigned units _ _ = trivial
    assigned (lists ⦃ A ⦄) ρ = spine-self (assigned A ρ)
    assigned (pairs ⦃ A ⦄ ⦃ B ⦄) ρ (x , y) = pair′ (assigned A ρ x) (assigned B ρ y)
    assigned (sums ⦃ A ⦄) ρ (inl x) = first′ (assigned A ρ x)
    assigned (sums ⦃ _ ⦄ ⦃ B ⦄) ρ (inr y) = second′ (assigned B ρ y)

    private
      Reads : ∀ {X : Set} → (X → Value) → Rel → Set
      Reads {X} f P = ∀ {x y} → P x y → Σ X λ z → f z ≡ x

      read-spine : ∀ {X} {P} {f : X → Value} → Reads f P → Reads (cells ∘ map f) (Spine P)
      read-spine h empty′ = [] , refl
      read-spine h (cell′ l r) =
        let a , p = h l
            b , q = read-spine h r
        in (a ∷ b) , cong₂ (pack item) p q

    -- In the reverse direction, the logical relation excludes neutral
    -- or ill-shaped results without choosing any default for them.
    reflect : ∀ (A : Layout a) ρ → Reads (encode A ρ) (Related a)
    reflect ints _ (scalar i) = i , refl
    reflect bits _ (scalar b) = b , refl
    reflect units _ trivial = tt , refl
    reflect (lists ⦃ A ⦄) ρ = read-spine (reflect A ρ)
    reflect (pairs ⦃ A ⦄ ⦃ B ⦄) ρ (pair′ l r) =
      let a , p = reflect A ρ l
          b , q = reflect B ρ r
      in (a , b) , cong₂ (pack tuple) p q
    reflect (sums ⦃ A ⦄) ρ (first′ l) =
      let a , p = reflect A ρ l in inl a , cong (wrap left) p
    reflect (sums ⦃ _ ⦄ ⦃ B ⦄) ρ (second′ r) =
      let b , p = reflect B ρ r in inr b , cong (wrap right) p

-- The first source parameter is at the head of the machine environment
-- and the top of the kernel telescope. A tail may have any mixture of
-- closed data types.
data Inputs : List Ty → SSet where
  instance
    nil : Inputs []
    push : ∀ {a ts} → ⦃ _ : Layout a ⦄ → ⦃ _ : Inputs ts ⦄ → Inputs (a ∷ ts)

context : ∀ {ts} → Inputs ts → K.Ctx lzero
context nil = K.ε
context (push ⦃ A ⦄ ⦃ rest ⦄) = K._▻_ (context rest) (Types.ty (context rest) A)

module Caller {m : ℕ} (D : Language.Program (Fin m)) where
  open Language (Fin m)
  open Rel D using (Envs; nil′; extend; base)

  arguments : ∀ {ts} (I : Inputs ts) → M.Env (context I) →
    Σ Env λ ρ → Envs base (map (λ a → a , free) ts) ρ ρ
  arguments nil _ = [] , nil′
  arguments (push ⦃ A ⦄ ⦃ rest ⦄) (γ , x) =
    let ρ , h = arguments rest γ
    in (encode A γ x ∷ ρ) , extend (Checked.assigned D A γ x) tt h
    where open Values {m} (context rest)

  -- Recover the kernel caller from the actual suffix of a related
  -- machine environment, respecting the order of equal-typed inputs.
  reconstruct : ∀ {ts ρ ξ} (I : Inputs ts) →
    Envs base (map (λ a → a , free) ts) ρ ξ →
    Σ (M.Env (context I)) λ γ → fst (arguments I γ) ≡ ρ
  reconstruct nil nil′ = tt , refl
  reconstruct (push ⦃ A ⦄ ⦃ rest ⦄) (extend h _ hs) =
    let γ , e = reconstruct rest hs
        x , p = Checked.reflect D A γ h
    in (γ , x) , cong₂ _∷_ p e
    where open Values {m} (context rest)
