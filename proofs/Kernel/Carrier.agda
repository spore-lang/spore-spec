{-# OPTIONS --safe --without-K #-}

module Kernel.Carrier where

open import Foundation
open import Arithmetic.Integer using (ℤ; pos)
open import Arithmetic.Euclidean using (is-nonzero)
open import Arithmetic.Primitive using (When)

-- The observation is typed, including the sequence of projections.
-- Unselected siblings need no realization. A change of the type of
-- the object, however, must be justified before selecting any field.
data View : Set₁ where
  atom : Set → View
  product arrow : View → View → View

El : View → Set
El (atom X) = X
El (product A B) = El A × El B
El (arrow A B) = El A → El B

private
  variable
    A B C : View
    i j k : Level
    X : Set i
    Y : Set j
    Z : Set k

data Select : View → View → Set₁ where
  whole : Select A A
  left : Select A B → Select (product A C) B
  right : Select A B → Select (product C A) B

select : Select A B → El A → El B
select whole x = x
select (left p) x = select p (fst x)
select (right p) x = select p (snd x)

module Audit (Key : Set) (Assumption : Key → Set₁) where
  Env : Set₁
  Env = (k : Key) → Assumption k

  Given : List Key → Set₁
  Given ks = ∀ {k} → At k ks → Assumption k

  record Plan {u} {R : Set u} (spec : Env → R) : Set (lsuc lzero ⊔ u) where
    constructor plan
    field
      uses : List Key
      supply : Given uses → R
      agrees : ∀ ρ → supply (λ {k} _ → ρ k) ≡ spec ρ
  open Plan public

  pure : (x : X) → Plan (λ _ → x)
  pure x = plan [] (λ _ → x) (λ _ → refl)

  obtain : (k : Key) (f : Assumption k → X) → Plan (λ ρ → f (ρ k))
  obtain k f = plan (k ∷ []) (λ h → f (h here)) (λ _ → refl)

  before : ∀ {k : Key} {ks} ls → At k ks → At k (ks ++ ls)
  before ls here = here
  before ls (there p) = there (before ls p)

  after : ∀ {k : Key} {ls} ks → At k ls → At k (ks ++ ls)
  after [] p = p
  after (_ ∷ ks) p = there (after ks p)

  combine : {x : Env → X} {y : Env → Y} (f : X → Y → Z) →
            Plan x → Plan y → Plan (λ ρ → f (x ρ) (y ρ))
  combine f (plan xs l p) (plan ys r q) =
    plan (xs ++ ys) (λ h → f (l (λ p → h (before ys p))) (r (λ p → h (after xs p))))
      (λ ρ → cong₂ f (p ρ) (q ρ))


  -- Inputs may be open. An external assumption has a typed slot.
  -- Changing a carrier needs an actual equality in the supplied
  -- environment. Replacing it by a path uses path-to-id first.
  data Input : View → Set₁ where
    known : El A → Input A
    external : (k : Key) → (Assumption k → El A) → Input A
    pack : Input A → Input B → Input (product A B)
    fst′ : Input (product A B) → Input A
    snd′ : Input (product A B) → Input B
    call : Input (arrow A B) → Input A → Input B
    change : {p : Env → El A ≡ El B} → Plan p → Input A → Input B

  full : Input A → Env → El A
  full (known x) ρ = x
  full (external k f) ρ = f (ρ k)
  full (pack a b) ρ = full a ρ , full b ρ
  full (fst′ t) ρ = fst (full t ρ)
  full (snd′ t) ρ = snd (full t ρ)
  full (call f a) ρ = full f ρ (full a ρ)
  full (change {p = p} _ t) ρ = cast (p ρ) (full t ρ)

  -- Audit *before* erasure. Compilation of the observation also gives
  -- a theorem that it agrees with full in every realizing environment.
  inspect : (t : Input A) (d : Select A B) → Plan (λ ρ → select d (full t ρ))
  inspect (known x) d = pure (select d x)
  inspect (external k f) d = obtain k (λ a → select d (f a))
  inspect (pack a b) whole = combine _,_ (inspect a whole) (inspect b whole)
  inspect (pack a b) (left d) = inspect a d
  inspect (pack a b) (right d) = inspect b d
  inspect (fst′ t) d = inspect t (left d)
  inspect (snd′ t) d = inspect t (right d)
  inspect (call f a) d =
    combine (λ h x → select d (h x)) (inspect f whole) (inspect a whole)
  inspect (change eq t) d =
    combine (λ p x → select d (cast p x)) eq (inspect t whole)

  secure : (t : Input A) (d : Select A B) → uses (inspect t d) ≡ [] → El B
  secure t d e = supply (inspect t d) (subst Given (sym e) (λ ()))

  no-explosion : (t : Input A) (d : Select A (atom ⊥)) → ¬ (uses (inspect t d) ≡ [])
  no-explosion = secure

  no-zero : (t : Input A) (d : Select A (atom (When (is-nonzero (pos 0))))) →
            ¬ (uses (inspect t d) ≡ [])
  no-zero = secure


module Examples where
  interface : Bool → Set₁
  interface false = ⊤ ≡ ⊥
  interface true = ⊥ ≡ ⊤

  open Audit Bool interface

  bad : Input (atom ⊥)
  bad = external false (λ p → cast p tt)

  independent : Input (product (atom ⊥) (atom ℤ))
  independent = pack bad (known (pos 4))

  good : secure independent (right whole) refl ≡ pos 4
  good = refl

  boxed : Input (product (atom ⊥) (atom ℕ))
  boxed = change {A = product (atom ⊤) (atom ℕ)}
    (obtain false (cong (λ X → X × ℕ))) (pack (known tt) (known 0))

  projected : uses (inspect (fst′ boxed) whole) ≡ (false ∷ [])
  projected = refl

  expose : Input (arrow (atom ⊤) (atom ⊥))
  expose = change {A = arrow (atom ⊥) (atom ⊥)}
    (obtain true (cong (λ X → X → ⊥))) (known id)

  applied : uses (inspect (call expose (known tt)) whole) ≡ (true ∷ [])
  applied = refl
