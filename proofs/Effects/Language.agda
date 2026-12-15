{-# OPTIONS --safe --without-K --two-level #-}

module Effects.Language where

open import Agda.Primitive using (SSetω)
open import Syntax
open import Model using (Env; ⊥; sound; evaluate; interpret; substitute; transport; cong; conversion)
open import Foundation using (⊤; tt; inl; _,_; _≡_) renaming (refl to rfl)
open import Effects.Tree using (Signature; signature; Command; Reply; ∅; _⊕_)
import Effects.Scoped as E

private variable
  M N : Signature
  Y : Set

-- O bounds ordinary calls. M contains the requests that must be answered.
-- These indices keep an outstanding obligation visible to outer contexts.
-- A cleanup is a Program, so it has no variable for the ambient resumption.
data Scoped : ∀ {g i} (Γ : Ctx g) → Signature → Signature → Ty Γ i → SSetω
data Clause : ∀ {g i} (Γ : Ctx g) → Signature → Signature → Set → Ty Γ i → SSetω
data Steps : ∀ {g i} (Γ : Ctx g) → Signature → Signature → Set → Ty Γ i → SSetω

data Scoped where
  ordinary : Program Γ S A → Scoped Γ S M A
  mandatory : Program Γ M A → Scoped Γ S M A
  defer : Program Γ M Unit → Scoped Γ S M A → Scoped Γ S M A
  bind : {D : Ty Γ j} → Scoped Γ S M D → Scoped (Γ ▻ D) S M (A [ wk ]) → Scoped Γ S M A
  pair-result : Scoped Γ S M A → Scoped (Γ ▻ A) S M B → Scoped Γ S M (Σ A B)
  restrict : Scoped Γ S M A → (σ : Sub Δ Γ) → Scoped Δ S M (A [ σ ])
  change : {D : Ty Γ i} → A ≈ D → Scoped Γ S M A → Scoped Γ S M D
  handle : {D : Ty Γ j} → Scoped Γ (S ⊕ T) (M ⊕ N) D → Scoped (Γ ▻ D) T N (A [ wk ]) →
           ((q : Command S) → Clause Γ T N (Reply S q) A) →
           ((q : Command M) → Program Γ N (payload (Reply M q))) →
           Scoped Γ T N A

data Clause where
  drop : Scoped Γ T N A → Clause Γ T N X A
  keep : Steps Γ T N X A → Clause Γ T N X A

data Steps where
  leave : Tm Γ A → Steps Γ T N X A
  reply : Tm Γ (payload X) → Scoped (Γ ▻ A) T N (A [ wk ]) → Steps Γ T N X A
  before : Scoped Γ T N (payload Y) → (Y → Steps Γ T N X A) → Steps Γ T N X A
  register : Program Γ N Unit → Steps Γ T N X A → Steps Γ T N X A

eval : Scoped Γ S M A → (ρ : Env Γ) → E.Block S M (interpret A ρ)
arm : Clause Γ T N X A → (ρ : Env Γ) → E.Arm T N X (interpret A ρ)
script : Steps Γ T N X A → (ρ : Env Γ) → E.Script T N X (interpret A ρ)

eval (ordinary p) ρ = E.ordinary (evaluate p ρ)
eval (mandatory p) ρ = E.mandatory (evaluate p ρ)
eval (defer action body) ρ = E.defer (evaluate action ρ) (eval body ρ)
eval (bind t b) ρ = eval t ρ E.then λ x → eval b (ρ , x)
eval (pair-result t b) ρ = eval t ρ E.then λ x → eval b (ρ , x) E.then λ y → E.yield (x , y)
eval (restrict p σ) ρ = eval p (substitute σ ρ)
eval (change p v) ρ = transport (cong (λ F → E.Block _ _ (F ρ)) (conversion p)) (eval v ρ)
eval (handle p ret arms serve) ρ =
  E.handle (λ x → eval ret (ρ , x)) (λ q → arm (arms q) ρ) (λ q → evaluate (serve q) ρ) (eval p ρ)

arm (drop b) ρ = E.explicit (eval b ρ)
arm (keep s) ρ = E.named (script s ρ)

script (leave a) ρ = E.leave (sound a ρ)
script (reply r after) ρ = E.resume (sound r ρ) (λ a → eval after (ρ , a))
script (before x f) ρ = E.prefix (eval x ρ) (λ a → script (f a) ρ)
script (register job s) ρ = E.register (evaluate job ρ) (script s ρ)

-- Substitution changes the lexical environment of the saved action at
-- registration. Bindings introduced by the body cannot shadow it.
lexical : (job : Program Γ M Unit) (p : Scoped Γ S M A) (σ : Sub Δ Γ) (ρ : Env Δ) →
          eval (restrict (defer job p) σ) ρ ≡
          E.defer (evaluate job (substitute σ ρ)) (eval p (substitute σ ρ))
lexical job p σ ρ = rfl

total : (p : Scoped Γ S M A) (ρ : Env Γ) → E.Finishes (eval p ρ)
total p ρ = E.finite-block (eval p ρ)

closed : Scoped ε ∅ ∅ A → interpret A tt
closed p = E.run-block (eval p tt)

consistent : Scoped ε ∅ ∅ Empty → ⊥
consistent = closed

-- One ordinary request, one registered action. Both use the same
-- signature. The cleanup is answered on every exit, but only resuming
-- the ordinary request reaches the normal return clause.
module Exit where
  tick : Signature
  tick = signature ⊤ (λ _ → ⊤)

  prompt : Program ε (tick ⊕ ∅) Nat
  prompt = let-in (perform (tick ⊕ ∅) (literal (inl tt)))
                  (return (cast (rev (sub-Nat wk)) (suc zero)))

  cleanup : Program ε (tick ⊕ ∅) Unit
  cleanup = let-in (perform (tick ⊕ ∅) (literal (inl tt)))
                   (return (cast (rev (sub-Unit wk)) unit))

  closing : Scoped ε (tick ⊕ ∅) (tick ⊕ ∅) Nat
  closing = defer cleanup (ordinary prompt)

  example : Clause ε ∅ ∅ ⊤ Nat → Scoped ε ∅ ∅ Nat
  example clause =
    handle closing (ordinary (return (cast (rev (sub-Nat wk)) (suc (cast (sub-Nat wk) top)))))
      (λ _ → clause) (λ _ → return (literal tt))

  explicit-exit : closed (example (drop (ordinary (return zero)))) ≡ 0
  explicit-exit = rfl

  unused-exit : closed (example (keep (leave zero))) ≡ 0
  unused-exit = rfl

  resumed-exit : closed (example (keep (reply (literal tt) (ordinary (return top))))) ≡ 2
  resumed-exit = rfl
