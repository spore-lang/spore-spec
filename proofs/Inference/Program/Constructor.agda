{-# OPTIONS --safe --without-K #-}

-- Read the same constructor as an open value, a callback expression
-- and a value at the actual caller. Agreement is proved on the shape,
-- including a tag with a payload before later dependent fields.
open import Inference.Program.Syntax hiding (fields)

module Inference.Program.Constructor {Name : Set} (D : Language.Program Name) where

open import Foundation
open Language Name hiding (body; result; domains)
open import Evidence.Decision using (nat?)
open import Cartesian.Decision using (choice?)
open import Inference.Program.Shape public using (Head; product′; alternative; boolean; prefixed; indexed; cut; join)
import Inference.Program.Shape as Shape
import Inference.Program.Readback Name as R
import Inference.Program.Substitution D as Sub
import Inference.Telescope as Telescope
import Inference.Specialization as Specialization

-- Separate data readback (including neutral indices) from rigid names
-- in the surrounding signature. No reserved range of source names.
symbols = choice? nat? nat?
module T = Telescope symbols
module Sp = Specialization symbols
open T using (Code; ref; _∙_; rigid; prior; _∗_; fn; _⊛_)

private
  _>>=_ = then-match

embed : R.Code → Code
embed (R.ref i) = ref (inl i)
embed (x R.∙ y) = embed x ∙ embed y

quote-one : Value → Choice Code
quote-one v = then-match (R.read v) λ x → hit (embed x)

quote-all : Env → Choice (List Code)
quote-all [] = hit []
quote-all (x ∷ xs) = do
  t ← quote-one x
  ts ← quote-all xs
  hit (t ∷ ts)

variables : ℕ → ℕ → Env
variables i zero = []
variables i (suc n) = neutral i ∷ variables (suc i) n

Substitution = ℕ → Value

-- The tail is the caller's assignment to the other parameters. Only
-- the field slots are replaced when opening this constructor.
prefix : Env → Substitution → Substitution
prefix [] σ = σ
prefix (x ∷ xs) σ zero = x
prefix (x ∷ xs) σ (suc i) = prefix xs σ i

offset : ∀ σ i n → Sub.env σ (variables (suc i) n) ≡ Sub.env (σ ∘ suc) (variables i n)
offset σ i zero = refl
offset σ i (suc n) = cong (σ (suc i) ∷_) (offset σ (suc i) n)

supplied : ∀ xs σ → Sub.env (prefix xs σ) (variables 0 (length xs)) ≡ xs
supplied [] σ = refl
supplied (x ∷ xs) σ = cong (x ∷_) (trans (offset (prefix (x ∷ xs) σ) 0 (length xs)) (supplied xs σ))

outside : ∀ xs σ i → prefix xs σ (length xs + i) ≡ σ i
outside [] σ i = refl
outside (_ ∷ xs) σ i = outside xs σ i

private
  after : ∀ xs σ n → Sub.env (prefix xs σ) (variables (length xs) n) ≡ Sub.env σ (variables 0 n)
  after [] σ n = refl
  after (x ∷ xs) σ n = trans (offset (prefix (x ∷ xs) σ) (length xs) n) (after xs σ n)

-- The callback's result type uses the constructor built from its
-- *own* parameters. The motive instead uses the original scrutinee.
-- They are compared only after the operands have been recovered.
node : ℕ → T.Pattern
node i = rigid (ref (inl i))

abstract-name : ℕ → T.Pattern
abstract-name i = rigid (ref (inr (suc i)))

unit-type : Code
unit-type = ref (inr zero)

bool-type : Code
bool-type = ref (inr 4)

projections : ℕ → ℕ → List T.Pattern
projections _ zero = []
projections i (suc n) = prior i ∷ projections (suc i) n

data-shape : Shape.Builder Value
data-shape = Shape.builder one flag (pack tuple) wrap

private
  flag-pattern : Bool → T.Pattern
  flag-pattern false = node 0
  flag-pattern true = node 1

  tag′ : Side → ℕ
  tag′ left = 3
  tag′ right = 4

code-shape : Shape.Builder T.Pattern
code-shape = Shape.builder (node 2) flag-pattern (λ x y → node 1 ∗ x ∗ y) (λ s → node (tag′ s) ∗_)

open Shape.Builder data-shape public using (make; payload)

constructed : Head → ℕ → T.Pattern
constructed h n = Shape.Builder.make code-shape h (projections 0 n)

private
  module Change (σ : Substitution) where
    Corresponds : Value → Value → Set
    Corresponds x y = Sub.val σ x ≡ y
    module Action = Shape.Preserve data-shape data-shape Corresponds refl (λ _ → refl)
      (cong₂ (pack tuple)) (λ s → cong (wrap s))
    aligned : ∀ xs → Shape.Aligned Corresponds xs (Sub.env σ xs)
    aligned [] = Shape.nil
    aligned (x ∷ xs) = Shape.cons refl (aligned xs)

  put-pair : ∀ x y → quote-one (pack tuple x y) ≡
    ((hit (ref (inl 1)) ⊛ quote-one x) ⊛ quote-one y)
  put-pair x y with R.read x | R.read y
  ... | miss | _ = refl
  ... | hit _ | miss = refl
  ... | hit _ | hit _ = refl

  inject-side : ∀ s x → quote-one (wrap s x) ≡ (hit (ref (inl (tag′ s))) ⊛ quote-one x)
  inject-side s x with s | R.read x
  ... | left | hit _ = refl
  ... | right | hit _ = refl
  ... | left | miss = refl
  ... | right | miss = refl

  module Read (ts : List Code) where
    Agrees : Value → T.Pattern → Set
    Agrees x p = quote-one x ≡ T.inst [] ts p

    bits : ∀ b → Agrees (flag b) (flag-pattern b)
    bits true = refl
    bits false = refl
    module Together = Shape.Preserve data-shape code-shape Agrees refl bits
      (λ {x} {y} p q → trans (put-pair x y) (cong₂ _⊛_ (cong (hit (ref (inl 1)) ⊛_) p) q))
      (λ s {x} p → trans (inject-side s x) (cong (hit (ref (inl (tag′ s))) ⊛_) p))

  -- Weakening a list of prior positions preserves the original
  -- correspondence, even when distinct fields have identical codes.
  lift : ∀ c ts xs i → Shape.Aligned (Read.Agrees ts) xs (projections i (length xs)) →
    Shape.Aligned (Read.Agrees (c ∷ ts)) xs (projections (suc i) (length xs))
  lift c ts [] i Shape.nil = Shape.nil
  lift c ts (_ ∷ xs) i (Shape.cons p ps) = Shape.cons p (lift c ts xs (suc i) ps)

  positions : ∀ xs {ts} → quote-all xs ≡ hit ts →
    Shape.Aligned (Read.Agrees ts) xs (projections 0 (length xs))
  positions [] refl = Shape.nil
  positions (x ∷ xs) e with quote-one x in q | quote-all xs in r | e
  ... | miss | _ | ()
  ... | hit _ | miss | ()
  ... | hit c | hit ts | refl = Shape.cons q (lift c ts xs 0 (positions xs r))

-- The source projections of a tested field refer to the original
-- record. The binding telescope instead contains its opened payload.
slots-in : Head → T.Pattern → T.Pattern
slots-in (prefixed h n) = Sp.nested n (constructed h n)
slots-in _ = λ p → p

private
  width : ∀ xs {ts} → quote-all xs ≡ hit ts → length xs ≡ length ts
  width [] refl = refl
  width (x ∷ xs) e with quote-one x | quote-all xs in q | e
  ... | miss | _ | ()
  ... | hit _ | miss | ()
  ... | hit _ | hit _ | refl = cong suc (width xs q)

  assemble-for : ∀ h xs {ts} → quote-all xs ≡ hit ts →
    T.inst [] ts (constructed h (length ts)) ≡ quote-one (make h xs)
  assemble-for h xs {ts} e rewrite sym (width xs e) = sym (Read.Together.whole ts h (positions xs e))

record Constructor : Set where
  constructor form
  field
    head : Head
    types : List T.Pattern

  fresh = variables 0 (length types)

  value = make head fresh

  environment : ℕ → Env
  environment n = value ∷ variables (length types) n

  at-fields : ∀ xs → length types ≡ length xs → ∀ σ →
    Sub.val (prefix xs σ) value ≡ make head xs
  at-fields xs h σ =
    trans (Change.Action.whole (prefix xs σ) head (Change.aligned (prefix xs σ) fresh))
      (cong (make head) (trans (cong (λ k → Sub.env (prefix xs σ) (variables 0 k)) h) (supplied xs σ)))

  open-at : (n : ℕ) (xs : Env) → length types ≡ length xs → (σ : Substitution) →
    Sub.env (prefix xs σ) (environment n) ≡ make head xs ∷ Sub.env σ (variables 0 n)
  open-at n xs h σ rewrite at-fields xs h σ | h | after xs σ n = refl

  expression = constructed head (length types)

  assemble : ∀ xs {ts} → length types ≡ length xs → quote-all xs ≡ hit ts →
    T.inst [] ts expression ≡ quote-one (make head xs)
  assemble xs h e rewrite trans h (width xs e) = assemble-for head xs e

  handler-type : T.Pattern → T.Declaration
  handler-type p = fn [] types (Sp.rebuild expression (slots-in head p))

  -- Read a source motive on the opened payload and the remaining
  -- fields. This is the same as substituting the original, unflattened
  -- tag. The constructor code here comes from actual field values.
  nested-at : ∀ xs {ts tag} ys z p → length types ≡ length xs → quote-all xs ≡ hit ts →
    quote-one (make head xs) ≡ hit tag →
    T.inst [] (z ∷ (ts ++ ys)) (slots-in (prefixed head (length types)) p) ≡
    T.inst [] (z ∷ tag ∷ ys) p
  nested-at xs {ts} ys z p n q h rewrite trans n (width xs q) =
    Sp.nested-at [] ts ys z (constructed head (length ts)) p
      (trans (assemble-for head xs q) h)

extend : Constructor → List T.Pattern → Constructor
extend (form h ts) us = form (prefixed h (length ts)) (ts ++ us)
