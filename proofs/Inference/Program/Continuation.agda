{-# OPTIONS --safe --without-K #-}

-- A demanded subcomputation of a terminating run must itself return.
-- Its value can then be supplied to this or any other continuation.
open import Inference.Program.Syntax

module Inference.Program.Continuation {Name : Set} (D : Language.Program Name) where

open import Foundation
open Language Name
open import Inference.Program.Machine D
open import Inference.Program.Match Name using (probe; failed; found; blocked; module Rename)
import Inference.Program.Substitution D as S

private
  variable
    s t : State
    k : Stack
    v : Value

infix 5 _▹_
_▹_ : State → Stack → State
(j ▷ k) ▹ l = j ▷ (k ++ l)

Finishes : State → Set
Finishes s = Σ Value λ w → s ↝ (return w ▷ [])

module Identity where
  mutual
    unchanged : ∀ x → S.val neutral x ≡ x
    unchanged (neutral _) = refl
    unchanged (other _ _) = refl
    unchanged (lit _) = refl
    unchanged (flag _) = refl
    unchanged one = refl
    unchanged none = refl
    unchanged (pack k a b) = cong₂ (pack k) (unchanged a) (unchanged b)
    unchanged (wrap k a) = cong (wrap k) (unchanged a)
    unchanged (closure t ρ) = cong (closure t) (same ρ)
    unchanged (global _) = refl

    same : ∀ ρ → S.env neutral ρ ≡ ρ
    same [] = refl
    same (x ∷ ρ) = cong₂ _∷_ (unchanged x) (same ρ)

  retry′ : ∀ r → S.resume neutral r ≡ r
  retry′ (retry x ρ i bs) rewrite unchanged x | same ρ = refl

  job′ : ∀ j → S.task neutral j ≡ j
  job′ (run t ρ) rewrite same ρ = refl
  job′ (return x) rewrite unchanged x = refl
  job′ (call-zero f) = refl
  job′ (apply f x) rewrite unchanged f | unchanged x = refl
  job′ (select r) rewrite retry′ r = refl
  job′ (guards r gs t ρ) rewrite retry′ r | same ρ = refl

  frame′ : ∀ f → S.frame neutral f ≡ f
  frame′ (fun a ρ) rewrite same ρ = refl
  frame′ (arg x) rewrite unchanged x = refl
  frame′ (first c t ρ) rewrite same ρ = refl
  frame′ (second c v) rewrite unchanged v = refl
  frame′ (side _) = refl
  frame′ (let-body t ρ) rewrite same ρ = refl
  frame′ (cases bs ρ) rewrite same ρ = refl
  frame′ (guard r p gs b ρ) rewrite retry′ r | same ρ = refl

  stack′ : ∀ l → map (S.frame neutral) l ≡ l
  stack′ [] = refl
  stack′ (x ∷ xs) = cong₂ _∷_ (frame′ x) (stack′ xs)

  plug : ∀ s k → S.plug neutral k s ≡ s ▹ k
  plug (j ▷ l) k rewrite stack′ l | job′ j = refl

append : ∀ k → s ↝ t → s ▹ k ↝ t ▹ k
append {s} {t} k p with S.under neutral k p
... | q rewrite Identity.plug s k | Identity.plug t k = q

resume-run : ∀ {j v} → (j ▷ []) ↝ (return v ▷ []) → Runs j v
resume-run p k = follow (append k p)

private
  -- Adding a caller can only restart a stopped job at a return.
  ended : ∀ s k v → s ▹ k ≡ (return v ▷ []) → Finishes s
  ended (_ ▷ []) _ v refl = v , stop
  ended (_ ▷ _ ∷ _) _ _ ()

  terminal : ∀ s k → step s ≡ miss → Finishes (s ▹ k) → Finishes s
  terminal s k h (v , p) with frozen s k h
    where
    frozen : ∀ s k → step s ≡ miss → (Σ Value λ v → s ≡ (return v ▷ [])) ⊎ (step (s ▹ k) ≡ miss)
    frozen (run (var i) ρ ▷ _) _ h with at i ρ
    ... | miss = inr refl
    ... | hit _ with h
    ...   | ()
    frozen (run (integer _) _ ▷ _) _ ()
    frozen (run (bit _) _ ▷ _) _ ()
    frozen (run sole _ ▷ _) _ ()
    frozen (run (nil _) _ ▷ _) _ ()
    frozen (run (put _ _ _) _ ▷ _) _ ()
    frozen (run (inject _ _ _) _ ▷ _) _ ()
    frozen (run (grow _ _ _ _) _ ▷ _) _ ()
    frozen (run (lam _ _) _ ▷ _) _ ()
    frozen (run (app _ _) _ ▷ _) _ ()
    frozen (run (let-in _ _) _ ▷ _) _ ()
    frozen (run (entry _) _ ▷ _) _ ()
    frozen (run (invoke _ []) _ ▷ _) _ ()
    frozen (run (invoke _ (_ ∷ _)) _ ▷ _) _ ()
    frozen (call-zero _ ▷ _) _ ()
    frozen (run (match _ _) _ ▷ _) _ ()
    frozen (return v ▷ []) _ _ = inl (v , refl)
    frozen (return _ ▷ fun _ _ ∷ _) _ ()
    frozen (return _ ▷ arg _ ∷ _) _ ()
    frozen (return _ ▷ first _ _ _ ∷ _) _ ()
    frozen (return _ ▷ second _ _ ∷ _) _ ()
    frozen (return _ ▷ side _ ∷ _) _ ()
    frozen (return _ ▷ let-body _ _ ∷ _) _ ()
    frozen (return _ ▷ cases _ _ ∷ _) _ ()
    frozen (return v ▷ guard r p gs b ρ ∷ _) _ h with probe p v | h
    ... | blocked | _ = inr refl
    ... | failed | ()
    ... | found _ | ()
    frozen (apply (closure _ _) _ ▷ _) _ ()
    frozen (apply (global _) _ ▷ _) _ ()
    frozen (apply (neutral _) _ ▷ _) _ _ = inr refl
    frozen (apply (other _ _) _ ▷ _) _ _ = inr refl
    frozen (apply (lit _) _ ▷ _) _ _ = inr refl
    frozen (apply (flag _) _ ▷ _) _ _ = inr refl
    frozen (apply (one) _ ▷ _) _ _ = inr refl
    frozen (apply (none) _ ▷ _) _ _ = inr refl
    frozen (apply (pack _ _ _) _ ▷ _) _ _ = inr refl
    frozen (apply (wrap _ _) _ ▷ _) _ _ = inr refl
    frozen (select (retry _ _ _ end) ▷ _) _ _ = inr refl
    frozen (select (retry v _ _ (arm p _ _ _)) ▷ _) _ h with probe p v | h
    ... | blocked | _ = inr refl
    ... | failed | ()
    ... | found _ | ()
    frozen (guards _ done _ _ ▷ _) _ ()
    frozen (guards _ (check _ _ _) _ _ ▷ _) _ ()

  ... | inl (x , refl) = x , stop
  ... | inr z = ended s k v (fixed z p)

detach : ∀ s k → Finishes (s ▹ k) → Finishes s
detach s k (v , p) with S.split neutral k {s} (subst (_↝ (return v ▷ [])) (sym (Identity.plug s k)) p) refl
... | S.split-at t before blocked′ after =
  let x , h = terminal t k blocked′ (v , subst (_↝ (return v ▷ [])) (Identity.plug t k) after)
  in x , follow before h


-- Substitution commutes with a fresh slot even inside pending tests,
-- saved functions and retry environments. No frame is dropped.
extend : Value → (ℕ → Value) → ℕ → Value
extend v σ zero = v
extend v σ (suc i) = σ i

shift : State → State
shift = S.act (neutral ∘ suc)

module Fresh (v : Value) (σ : ℕ → Value) where
  module R = S (neutral ∘ suc)
  module T = S (extend v σ)
  module U = S σ
  open Rename suc (extend v σ) σ (λ _ → refl) using () renaming (value to unchanged; environment to same)

  retry′ : ∀ r → T.resume (R.resume r) ≡ U.resume r
  retry′ (retry x ρ i bs) rewrite unchanged x | same ρ = refl

  job′ : ∀ j → T.task (R.task j) ≡ U.task j
  job′ (run t ρ) rewrite same ρ = refl
  job′ (return x) rewrite unchanged x = refl
  job′ (call-zero f) = refl
  job′ (apply f x) rewrite unchanged f | unchanged x = refl
  job′ (select r) rewrite retry′ r = refl
  job′ (guards r gs t ρ) rewrite retry′ r | same ρ = refl

  frame′ : ∀ f → T.frame (R.frame f) ≡ U.frame f
  frame′ (fun a ρ) rewrite same ρ = refl
  frame′ (arg x) rewrite unchanged x = refl
  frame′ (first c t ρ) rewrite same ρ = refl
  frame′ (second c v) rewrite unchanged v = refl
  frame′ (side _) = refl
  frame′ (let-body t ρ) rewrite same ρ = refl
  frame′ (cases bs ρ) rewrite same ρ = refl
  frame′ (guard r p gs b ρ) rewrite retry′ r | same ρ = refl

  stack′ : ∀ l → map T.frame (map R.frame l) ≡ map U.frame l
  stack′ [] = refl
  stack′ (x ∷ xs) = cong₂ _∷_ (frame′ x) (stack′ xs)

  weaken : ∀ s k → T.plug k (shift s) ≡ U.plug k s
  weaken (j ▷ l) k rewrite ++-unit (map R.frame l) | stack′ l | job′ j = refl

  supplied : ∀ l k → T.plug k (return (neutral 0) ▷ map R.frame l) ≡ (return v ▷ (map U.frame l ++ k))
  supplied l k rewrite stack′ l = refl

private
  assoc : ∀ σ l r k → map (S.frame σ) (l ++ r) ++ k ≡ (map (S.frame σ) l ++ []) ++ (map (S.frame σ) r ++ k)
  assoc σ [] r k = refl
  assoc σ (x ∷ xs) r k = cong (S.frame σ x ∷_) (assoc σ xs r k)

-- The prefix is still a prefix after substitution, even when the
-- pending test will now succeed. The outside caller stays untouched.
prefix : ∀ σ s l k → t ↝ s ▹ l →
  S.plug σ k t ↝ (S.act σ s ▹ (map (S.frame σ) l ++ k))
prefix σ (j ▷ h) l k p = subst (_ ↝_) (cong (S.task σ j ▷_) (assoc σ h l k)) (S.under σ k p)

recover : ∀ σ s l → t ↝ s ▹ l → Finishes (S.act σ t) → Finishes (S.act σ s)
recover σ s l p (x , q) = detach (S.act σ s) _ (x , suffix (prefix σ s l [] p) q)

-- A stopped guard consumes the returned value in its first frame.
-- The retry and lexical scope stay inside the key. Everything else
-- is a consumer of the head supplied on a later assignment.
record Pending (s : State) : Set where
  constructor pending
  field
    core : State
    outside : Stack
    reached : s ↝ core ▹ outside

  consumer : State
  consumer = return (neutral 0) ▷ map (S.frame (neutral ∘ suc)) outside

  supply : ∀ σ {v} → S.act σ core ↝ (return v ▷ []) → ∀ k →
    S.plug σ k s ↝ S.plug (extend v σ) k consumer
  supply σ {v} q k = subst (S.plug σ k s ↝_) (sym (Fresh.supplied v σ outside k))
    (follow (prefix σ core outside k reached) (append (map (S.frame σ) outside ++ k) q))

split : s ↝ t → Pending s
split {t = return v ▷ f ∷ k} h = pending (return v ▷ f ∷ []) k h
split {t = j ▷ k} h = pending (j ▷ []) k h
