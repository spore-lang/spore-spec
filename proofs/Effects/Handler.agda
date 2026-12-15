{-# OPTIONS --safe --without-K #-}

module Effects.Handler where

open import Foundation
open import Effects.Tree

private
  variable
    i j : Level
    A : Set i
    B : Set j
    S T : Signature
    R : Set

-- An arm can issue outward requests before deciding, select zero or one
-- reply, and run an effectful suffix on the resumed result. Neither the
-- prefix nor the suffix has access to the resumption as a value.
data Decision (T : Signature) (R : Set) (B : Set j) : Set j where
  stop   : B → Decision T R B
  resume : R → (B → Tree T B) → Decision T R B

Arms : Signature → Signature → Set j → Set j
Arms S T B = (c : Command S) → Tree T (Decision T (Reply S c) B)

execute : (R → Tree T B) → Decision T R B → Tree T B
execute k (stop b) = done b
execute k (resume r after) = k r >>= after

handle : (A → Tree T B) → Arms S T B → Tree (S ⊕ T) A → Tree T B
handle normal arms (done a) = normal a
handle normal arms (ask (inl c) k) =
  arms c >>= execute (λ r → handle normal arms (k r))
handle normal arms (ask (inr c) k) =
  ask c λ r → handle normal arms (k r)

-- The incoming reply determines a strict subtree of the original program.
-- Deep resumption reinstalls the whole handler only around that subtree.
resume-law : (ret : A → Tree T B) (arms : Arms S T B)
             (c : Command S) (k : Reply S c → Tree (S ⊕ T) A)
             (r : Reply S c) (post : B → Tree T B) →
             arms c ≡ done (resume r post) →
             handle ret arms (ask (inl c) k) ≡ (handle ret arms (k r) >>= post)
resume-law ret arms c k r post p = cong (_>>= execute (λ x → handle ret arms (k x))) p

abort-law : (ret : A → Tree T B) (arms : Arms S T B)
            (c : Command S) (k : Reply S c → Tree (S ⊕ T) A) (b : B) →
            arms c ≡ done (stop b) → handle ret arms (ask (inl c) k) ≡ done b
abort-law ret arms c k b p = cong (_>>= execute (λ x → handle ret arms (k x))) p

forward-law : (ret : A → Tree T B) (arms : Arms S T B)
              (c : Command T) (k : Reply T c → Tree (S ⊕ T) A) →
              handle ret arms (ask (inr c) k) ≡ ask c (λ r → handle ret arms (k r))
forward-law ret arms c k = refl

handle-cong : (ret : A → Tree T B) (arms : Arms S T B)
              {x y : Tree (S ⊕ T) A} → x ≈ y → handle ret arms x ≈ handle ret arms y
handle-cong ret arms (result {a = a} refl) = same (ret a)
handle-cong ret arms (step (inr c) e) = step c λ r → handle-cong ret arms (e r)
handle-cong {T = T} {B = B} {S = S} ret arms (step (inl c) {f} {g} e) =
  congruent (execute (λ r → handle ret arms (f r)))
            (execute (λ r → handle ret arms (g r))) (same (arms c)) cases
  where
  cases : (d : Decision T (Reply S c) B) →
          execute (λ r → handle ret arms (f r)) d ≈ execute (λ r → handle ret arms (g r)) d
  cases (stop b) = result refl
  cases (resume r after) = congruent after after (handle-cong ret arms (e r)) (λ b → same (after b))

-- The trace records actual invocations of the selected continuation, not
-- outward requests made by an arm or further requests made by its child.
audit : Host T → (R → Tree T B) → Decision T R B → List R × B
audit h k (stop b) = [] , b
audit h k (resume r after) = (r ∷ []) , answer h (after (answer h (k r)))

agrees : (h : Host T) (k : R → Tree T B) (d : Decision T R B) →
         answer h (execute k d) ≡ snd (audit h k d)
agrees h k (stop b) = refl
agrees h k (resume r after) = answer-bind h (k r) after

data Affine {R : Set} : List R → Set where
  dropped : Affine []
  used : (r : R) → Affine (r ∷ [])

at-most-once : (h : Host T) (k : R → Tree T B) (prefix : Tree T (Decision T R B)) →
               Affine (fst (audit h k (answer h prefix)))
at-most-once h k prefix with answer h prefix
... | stop b = dropped
... | resume r after = used r

no-double : {x y : R} {xs : List R} → ¬ Affine (x ∷ y ∷ xs)
no-double ()

-- No choice of a response is manufactured by handling an empty reply.
never : Signature
never = signature ⊤ (λ _ → ⊥)

raise : Tree (never ⊕ T) A
raise = ask (inl tt) (λ ())

catch : B → Arms never T B
catch b _ = done (stop b)

caught : (b : B) (ret : A → Tree T B) → handle ret (catch b) raise ≡ done b
caught b ret = refl
