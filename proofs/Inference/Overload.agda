{-# OPTIONS --safe --without-K #-}

module Inference.Overload where

open import Foundation
open import Inference.Unique
open import Effects.Tree using (Tree; Signature; request; _>>=_; done; ask; _≈_; same; congruent; step)

private
  variable
    i j k ℓ : Level
    A : Set i
    P : A → Set j
    Q : A → Set k

-- The same priority discipline is used for exact matches before views
-- and for lexical evidence before evidence from permitted projections.
No : {A : Set i} → (A → Set j) → Set (i ⊔ j)
No {A = A} R = (a : A) → ¬ R a

Priority : {A : Set i} → (A → Set j) → (A → Set k) → A → Set (i ⊔ j ⊔ k)
Priority U V a = U a ⊎ (No U × V a)

prefer : Outcome P → Outcome Q → Outcome (Priority P Q)
prefer (none no-p) q = relabel
  (λ x v → inr (no-p , v))
  (λ { x (inl u) → abort (no-p x u) ; _ (inr (_ , v)) → v }) q
prefer (one x p only) q = one x (inl p) λ where
  y (inl v) → only y v
  y (inr (no-p , _)) → abort (no-p x p)
prefer (many x y p t ne) q = many x y (inl p) (inl t) ne

no-fallback : {p : Outcome P} {q : Outcome Q} {x : A} →
              Completed (prefer p q) x → (y : A) → P y → x ≡ y
no-fallback solved y h = principal solved y (inl h)

-- Each input position is compared against a principal type, never against
-- an expected result. There are no constructors for inserting arguments,
-- unpacking tuples or synthesizing refinements during selection.
data Align {i j} {Code : Set i} (R : Code → Code → Set j) :
           List Code → List Code → Set (i ⊔ j) where
  end : Align R [] []
  input : ∀ {a b as bs} → R a b → Align R as bs → Align R (a ∷ as) (b ∷ bs)

arity : {R : A → A → Set j} {xs ys : List A} →
        Align R xs ys → length xs ≡ length ys
arity end = refl
arity (input _ h) = cong suc (arity h)

aligned? : {R : A → A → Set j} → ((x y : A) → Dec (R x y)) →
           (xs ys : List A) → Dec (Align R xs ys)
aligned? d [] [] = yes end
aligned? d [] (y ∷ ys) = no λ ()
aligned? d (x ∷ xs) [] = no λ ()
aligned? d (x ∷ xs) (y ∷ ys) with d x y | aligned? d xs ys
... | yes h | yes t = yes (input h t)
... | no ne | _ = no λ { (input h t) → ne h }
... | _ | no ne = no λ { (input h t) → ne t }

module Pick {i j k} {Name : Set i} {Code : Set j} (eq : DecEq Name)
            (same-code : DecEq Code) (Up : Code → Code → Set k)
            (up? : (x y : Code) → Dec (Up x y)) (domain : Name → List Code)
            (args : List Code) where
  module Exact = Search eq (λ f → Align _≡_ args (domain f))
                        (λ f → aligned? same-code args (domain f))
  module View = Search eq (λ f → Align Up args (domain f))
                       (λ f → aligned? up? args (domain f))

  Best : List Name → Name → Set (i ⊔ j ⊔ k)
  Best xs = Priority (Exact.Fits xs) (View.Fits xs)

  pick : (xs : List Name) → Outcome (Best xs)
  pick xs = prefer (Exact.solve xs) (View.solve xs)

  transfer : ∀ {xs ys} → (∀ x → At x xs → At x ys) → (∀ x → At x ys → At x xs) →
             ∀ x → Best xs x → Best ys x
  transfer f g x (inl (at , h)) = inl (f x at , h)
  transfer f g x (inr (absent , at , h)) =
    inr ((λ y p → absent y (g y (fst p) , snd p)) , f x at , h)

  reorder : ∀ {xs ys} → (∀ x → At x xs → At x ys) → (∀ x → At x ys → At x xs) →
            status (pick xs) ≡ status (pick ys)
  reorder {xs} {ys} f g = invariant (transfer f g) (transfer g f) (pick xs) (pick ys)

  same-target : ∀ {xs ys x y} → (∀ z → At z xs → At z ys) → (∀ z → At z ys → At z xs) →
                Completed (pick xs) x → Completed (pick ys) y → x ≡ y
  same-target f g = conserves (transfer g f)

  -- No further selection takes place when specializing an already
  -- elaborated target. A newly selected container member must be checked
  -- against the specialized domain instead.
  Distinct : List Name → Set (i ⊔ j)
  Distinct xs = ∀ x y → At x xs → At y xs → domain x ≡ domain y → x ≡ y

  collision : ∀ {xs a b} → At a xs → At b xs → ¬ (a ≡ b) → domain a ≡ domain b →
              ¬ Distinct xs
  collision {a = a} {b} p q ne same-domain distinct = ne (distinct a b p q same-domain)

  symbol = pick
  direct = pick

  same-selection : (xs : List Name) → symbol xs ≡ direct xs
  same-selection _ = refl

-- Code exists only for the selected name and the ordinary precondition
-- is still required. The function expression precedes both operands.
module Invoke {i j k ℓ} {S : Signature} {Name : Set i}
              (X : Set j) (Y : Set k) (R : Set ℓ)
              (Pre : Name → X → Y → Set) where
  Target : Name → Set (j ⊔ k ⊔ ℓ)
  Target n = (x : X) (y : Y) → Pre n x y → Tree S R

  call : (n : Name) → Tree S (Target n) → Tree S (Σ X λ x → Tree S (Σ Y (Pre n x))) →
         Tree S R
  call n f args = f >>= λ g → args >>= λ where
    (x , more) → more >>= λ where
      (y , ok) → g x y ok

  perform : (n : Name) → ((a : Name) → Tree S (Target a)) →
            Tree S (Σ X λ x → Tree S (Σ Y (Pre n x))) → Tree S R
  perform n table = call n (table n)

  unselected : (n : Name) (f g : (a : Name) → Tree S (Target a)) → f n ≈ g n →
               (xs : Tree S (Σ X λ x → Tree S (Σ Y (Pre n x)))) →
               perform n f xs ≈ perform n g xs
  unselected n f g eq xs =
    let apply = λ (h : Target n) → call n (done h) xs
    in congruent apply apply eq λ h → same (apply h)
