{-# OPTIONS --safe --without-K #-}

module Inference.Unique where

open import Foundation

private
  variable
    i j k : Level
    A : Set i
    P : A → Set j
    Q : A → Set k

-- Candidates are locally generated normal forms, not a global database.
-- Multiple derivations of the same term never make the term ambiguous.
data Outcome {i j} {A : Set i} (P : A → Set j) : Set (i ⊔ j) where
  none : ((x : A) → ¬ P x) → Outcome P
  one : (x : A) → P x → ((y : A) → P y → x ≡ y) → Outcome P
  many : (x y : A) → P x → P y → ¬ (x ≡ y) → Outcome P

data Status : Set where missing unique ambiguous : Status

status : Outcome P → Status
status (none _) = missing
status (one _ _ _) = unique
status (many _ _ _ _ _) = ambiguous

relabel : (∀ x → P x → Q x) → (∀ x → Q x → P x) → Outcome P → Outcome Q
relabel f g (none no-p) = none λ x q → no-p x (g x q)
relabel f g (one x p only) = one x (f x p) (λ y q → only y (g y q))
relabel f g (many x y p q ne) = many x y (f x p) (f y q) ne

classify : (x y : Outcome P) → status x ≡ status y
classify (none _) (none _) = refl
classify (none no-p) (one b p _) = abort (no-p b p)
classify (none no-p) (many a _ p _ _) = abort (no-p a p)
classify (one a p _) (none no-p) = abort (no-p a p)
classify (one _ _ _) (one _ _ _) = refl
classify (one _ _ only) (many a b p q ne) = abort (ne (trans (sym (only a p)) (only b q)))
classify (many a _ p _ _) (none no-p) = abort (no-p a p)
classify (many a b p q ne) (one _ _ only) = abort (ne (trans (sym (only a p)) (only b q)))
classify (many _ _ _ _ _) (many _ _ _ _ _) = refl

invariant : (∀ x → P x → Q x) → (∀ x → Q x → P x) →
            (p : Outcome P) (q : Outcome Q) → status p ≡ status q
invariant f g p@(none _) q = classify (relabel f g p) q
invariant f g p@(one _ _ _) q = classify (relabel f g p) q
invariant f g p@(many _ _ _ _ _) q = classify (relabel f g p) q

-- A completed elaboration is indexed by the solver's actual result.
data Completed {i j} {A : Set i} {P : A → Set j} : Outcome P → A → Set (i ⊔ j) where
  emit : ∀ {a p only} → Completed (one a p only) a

sound : {o : Outcome P} {x : A} → Completed o x → P x
sound (emit {p = p}) = p

principal : {o : Outcome P} {x : A} → Completed o x → (y : A) → P y → x ≡ y
principal (emit {only = f}) = f

fails-closed : {o : Outcome P} → ¬ (status o ≡ unique) → (x : A) → ¬ Completed o x
fails-closed ne x emit = ne refl

conserves : (∀ x → Q x → P x) → {p : Outcome P} {q : Outcome Q} →
            {x y : A} → Completed p x → Completed q y → x ≡ y
conserves embeds {y = y} a b = principal a y (embeds y (sound b))

DecEq : Set i → Set i
DecEq X = (a b : X) → Dec (a ≡ b)

module Search {i j} {X : Set i} (eq : DecEq X) (Valid : X → Set j)
              (check : (x : X) → Dec (Valid x)) where
  Fits : List X → X → Set (i ⊔ j)
  Fits xs x = At x xs × Valid x

  keep : ∀ {x xs y} → Fits xs y → Fits (x ∷ xs) y
  keep (at , v) = there at , v

  discard : ∀ {x xs} → ¬ Valid x → ∀ y → Fits (x ∷ xs) y → Fits xs y
  discard bad y (here , v) = abort (bad v)
  discard bad y (there at , v) = at , v

  add : ∀ {x xs} → Valid x → Outcome (Fits xs) → Outcome (Fits (x ∷ xs))
  add {x} ok (none no-fit) = one x (here , ok) λ where
    .x (here , _) → refl
    y (there at , v) → abort (no-fit y (at , v))
  add {x} ok (many a b p q ne) = many a b (keep p) (keep q) ne
  add {x} ok (one a p only) with eq x a
  ... | no ne = many x a (here , ok) (keep p) ne
  ... | yes e = one x (here , ok) λ where
    .x (here , _) → refl
    y (there at , v) → trans e (only y (at , v))

  solve : (xs : List X) → Outcome (Fits xs)
  solve [] = none λ x → λ { (() , _) }
  solve (x ∷ xs) with check x
  ... | yes ok = add ok (solve xs)
  ... | no bad = relabel (λ _ → keep) (discard bad) (solve xs)

  reorder : (xs ys : List X) → (∀ x → At x xs → At x ys) → (∀ x → At x ys → At x xs) →
            status (solve xs) ≡ status (solve ys)
  reorder xs ys f g =
    invariant (λ x p → f x (fst p) , snd p) (λ x q → g x (fst q) , snd q) (solve xs) (solve ys)

  supplied : (x : X) → Valid x → Completed (solve (x ∷ [])) x
  supplied x v with check x
  ... | yes _ = emit
  ... | no bad = abort (bad v)

  substituted : {xs : List X} {x : X} → Completed (solve xs) x → Valid x
  substituted completed = snd (sound completed)


complete : (o : Outcome P) → (x : A) → P x → ((y : A) → P y → x ≡ y) → Completed o x
complete (none impossible) x p only = abort (impossible x p)
complete (one a q all) x p only = subst (Completed (one a q all)) (all x p) emit
complete (many a b p q ne) x r only = abort (ne (trans (sym (only a p)) (only b q)))

-- An explicit argument need not match any previous guess. It is checked
-- against the same constraints with the local domain restricted to itself.
module Example where
  bool? : DecEq Bool
  bool? true true = yes refl
  bool? true false = no λ ()
  bool? false true = no λ ()
  bool? false false = yes refl

  module Constant = Search bool? (λ _ → ⊤) (λ _ → yes tt)
  module Index = Search bool? (_≡ true) (λ x → bool? x true)

  no-inversion : status (Constant.solve (true ∷ false ∷ [])) ≡ ambiguous
  no-inversion = refl

  explicit : Completed (Constant.solve (false ∷ [])) false
  explicit = Constant.supplied false tt

  recover : Completed (Index.solve (false ∷ true ∷ true ∷ [])) true
  recover = emit

  inconsistent : status (Index.solve (false ∷ [])) ≡ missing
  inconsistent = refl
