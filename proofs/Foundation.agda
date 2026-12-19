{-# OPTIONS --safe --without-K #-}

module Foundation where

open import Agda.Primitive public using (Level; lzero; lsuc; _⊔_; Setω)
open import Agda.Builtin.Equality public using (_≡_; refl)
open import Agda.Builtin.Sigma public using (Σ; _,_; fst; snd)
open import Agda.Builtin.Unit public using (⊤; tt)
open import Agda.Builtin.Bool public using (Bool; true; false)
open import Agda.Builtin.Nat public using (zero; suc; _+_; _*_) renaming (Nat to ℕ)
open import Agda.Builtin.List public using (List; []; _∷_)

private
  variable
    i j k : Level
    A : Set i
    B : Set j
    C : Set k

infixr 5 _++_
infixr 4 _×_
infixr 3 _⊎_
infix  1 ¬_

data ⊥ : Set where

abort : ⊥ → A
abort ()

¬_ : Set i → Set i
¬ A = A → ⊥

_×_ : Set i → Set j → Set (i ⊔ j)
A × B = Σ A (λ _ → B)

data _⊎_ (A : Set i) (B : Set j) : Set (i ⊔ j) where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

id : A → A
id x = x

_∘_ : (B → C) → (A → B) → A → C
(f ∘ g) x = f (g x)

sym : {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : {x y : A} (f : A → B) → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : {x y : A} {u v : B} (f : A → B → C) → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

subst : (P : A → Set j) {x y : A} → x ≡ y → P x → P y
subst P refl p = p

cast : {X Y : Set i} → X ≡ Y → X → Y
cast refl x = x

_++_ : List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

++-assoc : (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
++-assoc [] ys zs = refl
++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

++-unit : (xs : List A) → xs ++ [] ≡ xs
++-unit [] = refl
++-unit (x ∷ xs) = cong (x ∷_) (++-unit xs)

map : (A → B) → List A → List B
map f [] = []
map f (x ∷ xs) = f x ∷ map f xs

length : List A → ℕ
length [] = zero
length (_ ∷ xs) = suc (length xs)

-- No decidable equality or proof irrelevance for A is required.
data At {i} {A : Set i} (x : A) : List A → Set i where
  here : ∀ {xs} → At x (x ∷ xs)
  there : ∀ {y xs} → At x xs → At x (y ∷ xs)

data Dec (A : Set i) : Set i where
  yes : A → Dec A
  no : ¬ A → Dec A
