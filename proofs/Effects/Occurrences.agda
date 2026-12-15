{-# OPTIONS --safe --without-K #-}

open import Foundation

-- Preserve occurrences without requiring decidable equality of actions,
-- environments, routes or even tickets. Two identical registrations have
-- different positions. The bijection is computed from the actual steps.
module Effects.Occurrences {i : Level} (Job : Set i) where

open import Effects.Ownership Job

record Inventory : Set (lsuc i) where
  constructor inv
  field
    Position : Set
    payload : Position → Job
open Inventory public

empty-set : Inventory
empty-set = inv ⊥ (λ ())

single : Job → Inventory
single x = inv ⊤ (λ _ → x)

infixr 5 _∪_
_∪_ : Inventory → Inventory → Inventory
a ∪ b = inv (Position a ⊎ Position b) λ where
  (inl x) → payload a x
  (inr y) → payload b y

infix 3 _≅_
record _≅_ (a b : Inventory) : Set i where
  constructor match
  field
    send : Position a → Position b
    source : Position b → Position a
    recover : ∀ x → source (send x) ≡ x
    cover : ∀ y → send (source y) ≡ y
    retain : ∀ x → payload b (send x) ≡ payload a x
open _≅_ public

private variable
  a b c d : Inventory

unchanged : a ≅ a
unchanged = match id id (λ _ → refl) (λ _ → refl) (λ _ → refl)

reverse : a ≅ b → b ≅ a
reverse {b = b} f = match (source f) (send f) (cover f) (recover f)
  λ x → trans (sym (retain f (source f x))) (cong (payload b) (cover f x))

infixr 4 _then_
_then_ : a ≅ b → b ≅ c → a ≅ c
f then g = match (send g ∘ send f) (source f ∘ source g)
  (λ x → trans (cong (source f) (recover g (send f x))) (recover f x))
  (λ y → trans (cong (send g) (cover f (source g y))) (cover g y))
  (λ x → trans (retain g (send f x)) (retain f x))

infixr 6 _both_
_both_ : a ≅ b → c ≅ d → (a ∪ c) ≅ (b ∪ d)
f both g = match
  (λ { (inl x) → inl (send f x) ; (inr y) → inr (send g y) })
  (λ { (inl x) → inl (source f x) ; (inr y) → inr (source g y) })
  (λ { (inl x) → cong inl (recover f x) ; (inr y) → cong inr (recover g y) })
  (λ { (inl x) → cong inl (cover f x) ; (inr y) → cong inr (cover g y) })
  (λ { (inl x) → retain f x ; (inr y) → retain g y })

drop-empty : empty-set ∪ a ≅ a
drop-empty = match (λ { (inr x) → x }) inr
  (λ { (inr x) → refl }) (λ x → refl) (λ { (inr x) → refl })

assoc : (a ∪ b) ∪ c ≅ a ∪ b ∪ c
assoc = match
  (λ { (inl (inl x)) → inl x ; (inl (inr y)) → inr (inl y) ; (inr z) → inr (inr z) })
  (λ { (inl x) → inl (inl x) ; (inr (inl y)) → inl (inr y) ; (inr (inr z)) → inr z })
  (λ { (inl (inl x)) → refl ; (inl (inr y)) → refl ; (inr z) → refl })
  (λ { (inl x) → refl ; (inr (inl y)) → refl ; (inr (inr z)) → refl })
  (λ { (inl (inl x)) → refl ; (inl (inr y)) → refl ; (inr z) → refl })

exchange : a ∪ b ∪ c ≅ b ∪ a ∪ c
exchange = match
  (λ { (inl x) → inr (inl x) ; (inr (inl y)) → inl y ; (inr (inr z)) → inr (inr z) })
  (λ { (inl x) → inr (inl x) ; (inr (inl y)) → inl y ; (inr (inr z)) → inr (inr z) })
  (λ { (inl x) → refl ; (inr (inl y)) → refl ; (inr (inr z)) → refl })
  (λ { (inl x) → refl ; (inr (inl y)) → refl ; (inr (inr z)) → refl })
  (λ { (inl x) → refl ; (inr (inl y)) → refl ; (inr (inr z)) → refl })

pending : Stack → Inventory
pending end = empty-set
pending (x ▷ s) = single x ∪ pending s
pending (boundary s) = pending s
pending (held p s) = pending p ∪ pending s

entries : List Job → Inventory
entries [] = empty-set
entries (x ∷ xs) = single x ∪ entries xs

split : (p s : Stack) → pending (p ∙ s) ≅ pending p ∪ pending s
split end s = reverse drop-empty
split (x ▷ p) s = unchanged both split p s then reverse assoc
split (boundary p) s = split p s
split (held t p) s = unchanged both split p s then reverse assoc

transfer : ∀ {s t} → Move s t → pending s ≅ pending t
transfer (suspend {p} {s}) = split p s
transfer (discard {p} {s}) = reverse (split p s)
transfer enter = unchanged
transfer exit = unchanged
transfer (resume {arm} {p} {s}) =
  split arm (held p s) then exchange then
  unchanged both reverse (split arm s) then reverse (split p (arm ∙ s))

-- Each job still pending at the cut or already started has exactly
-- one preimage in the input stack or the new registrations, and vice versa.
account : ∀ {s rs ds t} → Execution s rs ds t →
          pending s ∪ entries rs ≅ pending t ∪ entries ds
account halt = unchanged
account (move m run) = transfer m both unchanged then account run
account (register x run) = exchange then reverse assoc then account run
account (start x run) = assoc then unchanged both account run then exchange

complete : ∀ {rs ds} → Execution end rs ds end → entries rs ≅ entries ds
complete e = reverse drop-empty then account e then drop-empty

distinct : (f : a ≅ b) → ∀ {x y} → ¬ (x ≡ y) → ¬ (send f x ≡ send f y)
distinct f {x} {y} neq coincide =
  neq (trans (sym (recover f x)) (trans (cong (source f) coincide) (recover f y)))

-- The distinction is observable at the level of occurrences even when
-- both source statements schedule the very same closed action.
twice : ∀ {ds} (x : Job) (run : Execution end (x ∷ x ∷ []) ds end) →
        ¬ (send (complete run) (inl tt) ≡ send (complete run) (inr (inl tt)))
twice x run = distinct (complete run) (λ ())
