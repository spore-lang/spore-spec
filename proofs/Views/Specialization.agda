{-# OPTIONS --safe --without-K #-}

module Views.Specialization where

open import Foundation

-- An ordered spine of independent slots. Pick represents a visible sum
-- tag, not the identity of an implementation. The continuation can depend
-- on the value actually stored in every preceding slot.
data Visibility : Set where public-field private-field erased-field : Visibility

data Schema : Set₁ where
  end : Schema
  field′ : Visibility → (A : Set) → (A → Schema) → Schema
  pick : (I : Set) → (I → Schema) → Schema

Value : Schema → Set
Value end = ⊤
Value (field′ _ A tail) = Σ A (λ a → Value (tail a))
Value (pick I cases) = Σ I (λ i → Value (cases i))

private
  variable
    P Q R : Schema
    A I : Set
    v : Visibility
    tail : A → Schema
    cases : I → Schema

-- A relation header is elaborated into a plan. Keeping an open field,
-- fixing its implementation and supplying an extra child field are
-- distinct operations. A proof is just another dependent slot.
data Plan : Schema → Set₁ where
  finish : Plan end
  keep : ((a : A) → Plan (tail a)) → Plan (field′ v A tail)
  fix : (a : A) → Plan (tail a) → Plan (field′ v A tail)
  extend : Visibility → (A : Set) → (A → Plan P) → Plan P
  branches : (J : Set) (inject : J → I) → ((j : J) → Plan (cases (inject j))) →
             Plan (pick I cases)
  branch : (i : I) → Plan (cases i) → Plan (pick I cases)

-- Only the still-independent slots survive in the constructor. In
-- particular a fixed method or proof does not introduce another slot.
source : Plan P → Schema
source finish = end
source {field′ v A _} (keep k) = field′ v A (λ a → source (k a))
source (fix a p) = source p
source (extend v A k) = field′ v A (λ a → source (k a))
source (branches J f k) = pick J (λ j → source (k j))
source (branch i p) = source p

coerce : (p : Plan P) → Value (source p) → Value P
coerce finish _ = tt
coerce (keep k) (a , x) = a , coerce (k a) x
coerce (fix a p) x = a , coerce p x
coerce (extend _ _ k) (a , x) = coerce (k a) x
coerce (branches _ f k) (j , x) = f j , coerce (k j) x
coerce (branch i p) x = i , coerce p x

-- Refining a child again consumes the actual new schema, so there is
-- no slot in which a descendant could override an already fixed method.
data Route : Schema → Set₁ where
  root : Route P
  via : (p : Plan P) → Route (source p) → Route P

origin : Route P → Schema
origin {P} root = P
origin (via p r) = origin r

up : (r : Route P) → Value (origin r) → Value P
up root x = x
up (via p r) x = coerce p (up r x)

stable : (a : A) (p : Plan (tail a)) (r : Route (source p)) (x : Value (origin r)) →
         fst (up (via (fix {tail = tail} {v = v} a p) r) x) ≡ a
stable a p r x = refl

-- Rebuild is defined over all independent slots. It never consults
-- permissions and never compares method closures or receivers.
rebuild : (P : Schema) → Value P → Value P
rebuild end _ = tt
rebuild (field′ _ _ t) (a , x) = a , rebuild (t a) x
rebuild (pick _ t) (i , x) = i , rebuild (t i) x

eta : (P : Schema) → (x : Value P) → rebuild P x ≡ x
eta end tt = refl
eta (field′ _ _ t) (a , x) = cong (a ,_) (eta (t a) x)
eta (pick _ t) (i , x) = cong (i ,_) (eta (t i) x)

-- A path compares the tag, then the dependent payload transported along
-- that particular path. No proof irrelevance for the tag is used.
Equal : (P : Schema) → Value P → Value P → Set
Equal end _ _ = ⊤
Equal (field′ _ _ t) (a , x) (b , y) =
  Σ (a ≡ b) (λ e → Equal (t b) (subst (λ u → Value (t u)) e x) y)
Equal (pick _ t) (a , x) (b , y) =
  Σ (a ≡ b) (λ e → Equal (t b) (subst (λ u → Value (t u)) e x) y)

reflexive : (P : Schema) (x : Value P) → Equal P x x
reflexive end tt = tt
reflexive (field′ _ _ t) (a , x) = refl , reflexive (t a) x
reflexive (pick _ t) (a , x) = refl , reflexive (t a) x

components : (P : Schema) {x y : Value P} → x ≡ y → Equal P x y
components P {x} refl = reflexive P x

assemble : (P : Schema) {x y : Value P} → Equal P x y → x ≡ y
assemble end _ = refl
assemble (field′ _ _ t) {a , x} {.a , y} (refl , p) =
  cong (a ,_) (assemble (t a) p)
assemble (pick _ t) {a , x} {.a , y} (refl , p) =
  cong (a ,_) (assemble (t a) p)

coercion-law : (r : Route P) {x y : Value (origin r)} →
               Equal (origin r) x y → Equal P (up r x) (up r y)
coercion-law {P} r e = components P (cong (up r) (assemble (origin r) e))

module Diamond {X : Set} (f g : X → Value P)
               (square : (x : X) → Equal P (f x) (g x)) where
  path : (x : X) → f x ≡ g x
  path x = assemble _ (square x)

  downstream : (Q : Value P → Set) (observe : (v : Value P) → Q v) (x : X) →
               subst Q (path x) (observe (f x)) ≡ observe (g x)
  downstream Q observe x = apply (path x)
    where
    apply : ∀ {a b} (p : a ≡ b) → subst Q p (observe a) ≡ observe b
    apply refl = refl

module Default where
  -- A computational field, followed by a proof about its final value.
  contract : Schema
  contract = field′ public-field Bool λ b →
             field′ erased-field (b ≡ true) λ _ → end

  ordinary : Plan contract
  ordinary = fix true (fix refl finish)

  -- Replacing the first field changes the proof obligation. No program
  -- can reuse the original default evidence in this specialization.
  impossible : ¬ (Σ (false ≡ true) (λ _ → Plan end))
  impossible (() , _)

  -- Leave the evidence independent and the constructor still has to
  -- supply it, even if it was declared erased.
  deferred : Plan contract
  deferred = fix false (keep λ p → finish)

  uninhabited : ¬ Value (source deferred)
  uninhabited (() , _)

module FixedMethod where
  parent : Schema
  parent = field′ public-field (ℕ → ℕ) λ _ → end

  child : Plan parent
  child = extend private-field ℕ λ n → fix (λ k → n + k) finish

  tagged : Plan (source child)
  tagged = extend public-field Bool λ _ → keep λ _ → finish

  composed : (flag : Bool) (n k : ℕ) →
             fst (up (via child (via tagged root)) (flag , n , tt)) k ≡ n + k
  composed flag n k = refl
