{-# OPTIONS --safe --without-K #-}

module Effects.Dispatch where

open import Foundation
open import Arithmetic.Primitive using (When)
open import Inference.Unique
open import Effects.Activation using (module Origin)

-- Resolution is performed for a given request and a given arrow layer.
-- The membership test includes instantiation and label normalization.
-- Slots are lexical binder identities, not their names or set values.
module Resolve (Slot : Set) (eq : DecEq Slot) (member : Slot → Bool) where
  open Origin Slot public

  data Prior : Set where
    new : Prior
    known : Source → Prior

  matches : (s : Slot) → Dec (When (member s))
  matches s with member s
  ... | true = yes tt
  ... | false = no (λ ())

  module Candidate = Search eq (λ s → When (member s)) matches

  Fits : Prior → Bool → List Slot → Source → Set
  Fits (known s) _ _ t = s ≡ t
  Fits new true _ t = explicit ≡ t
  Fits new false _ explicit = ⊥
  Fits new false slots (through s) = Candidate.Fits slots s

  lift : {slots : List Slot} → Outcome (Candidate.Fits slots) → Outcome (Fits new false slots)
  lift (none absent) = none λ where
    explicit → id
    (through s) → absent s
  lift (one x p only) = one (through x) p λ where
    explicit ()
    (through s) q → cong through (only s q)
  lift (many x y p q neq) = many (through x) (through y) p q (λ { refl → neq refl })

  solve : (p : Prior) (concrete : Bool) (slots : List Slot) → Outcome (Fits p concrete slots)
  solve (known s) _ _ = one s refl (λ _ → id)
  solve new true _ = one explicit refl (λ _ → id)
  solve new false slots = lift (Candidate.solve slots)

  inherited : ∀ s b slots → Completed (solve (known s) b slots) s
  inherited s b slots = emit

  mixed : ∀ slots → Completed (solve new true slots) explicit
  mixed slots = emit

  -- A known match survives inclusion even if the wider bound lists
  -- a concrete occurrence or additional abstract sources.
  forward : ∀ {p b xs s} → Completed (solve p b xs) s →
            ∀ b′ ys → Completed (solve (known s) b′ ys) s
  forward {s = s} _ = inherited s

  multiple : ∀ {x y xs} → At x xs → At y xs → When (member x) → When (member y) →
             ¬ (x ≡ y) → (s : Source) → ¬ Completed (solve new false xs) s
  multiple {x} {y} a b p q neq s ok =
    cancel (trans (sym (principal ok (through x) (a , p))) (principal ok (through y) (b , q)))
    where
      cancel : through x ≡ through y → ⊥
      cancel refl = neq refl

  duplicate : (s : Slot) → When (member s) →
              Completed (solve new false (s ∷ s ∷ [])) (through s)
  duplicate s h = complete _ (through s) (here , h) λ where
    explicit ()
    (through .s) (here , _) → refl
    (through .s) (there here , _) → refl

  reorder : ∀ {p b xs ys} → (∀ s → At s xs → At s ys) → (∀ s → At s ys → At s xs) →
            status (solve p b xs) ≡ status (solve p b ys)
  reorder {known _} f g = refl
  reorder {new} {true} f g = refl
  reorder {new} {false} {xs} {ys} f g =
    invariant (convert f) (convert g) (solve new false xs) (solve new false ys)
    where
      convert : ∀ {xs ys} → (∀ s → At s xs → At s ys) →
                ∀ o → Fits new false xs o → Fits new false ys o
      convert h explicit ()
      convert h (through s) (i , v) = h s i , v

-- Two consequences relevant to specialization. If the two destinations
-- disagree, deleting the sole distinguishing input cannot implement both
-- behaviours. Collapsing two explicit instances into one label creates
-- the same obstruction to a label-only dispatch table.
module Collision where
  different : ¬ (1 ≡ 2)
  different ()

  erased : ¬ Σ (⊤ → ℕ) (λ f → (f tt ≡ 1) × (f tt ≡ 2))
  erased (f , p , q) = different (trans (sym p) q)

  merged : ∀ {L : Set} {a b : L} → a ≡ b → ¬ Σ (L → ℕ) (λ f → (f a ≡ 1) × (f b ≡ 2))
  merged e (f , p , q) = different (trans (sym p) (trans (cong f e) q))

  same? : DecEq Bool
  same? true true = yes refl
  same? true false = no (λ ())
  same? false true = no (λ ())
  same? false false = yes refl

  module R = Resolve Bool same? (λ _ → true)

  ambiguous-source : status (R.solve R.new false (false ∷ true ∷ [])) ≡ ambiguous
  ambiguous-source = refl

  repeated-source : status (R.solve R.new false (true ∷ true ∷ [])) ≡ unique
  repeated-source = refl
