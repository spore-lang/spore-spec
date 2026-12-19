{-# OPTIONS --safe --without-K #-}

module Model where

open import Syntax
open import Agda.Builtin.Equality using (_≡_) renaming (refl to rfl)
open import Agda.Builtin.Sigma using (_,_) renaming (Σ to Pair; fst to π₁; snd to π₂)
open import Agda.Builtin.Nat using () renaming (Nat to ℕ; zero to z; suc to s)
open import Agda.Builtin.Unit using (⊤; tt)

data ⊥ : Set where

absurd : {X : Set i} → ⊥ → X
absurd ()

transport : {X Y : Set i} → X ≡ Y → X → Y
transport rfl x = x

inverse : {X : Set i} {x y : X} → x ≡ y → y ≡ x
inverse rfl = rfl

trans : {X : Set i} {x y z : X} → x ≡ y → y ≡ z → x ≡ z
trans rfl p = p

cong : {X : Set i} {Y : Set j} {x y : X} (f : X → Y) → x ≡ y → f x ≡ f y
cong f rfl = rfl

id-elim : {X : Set i} {a b : X} (C : (x : X) → a ≡ x → Set j) →
  C a rfl → (p : a ≡ b) → C b p
id-elim C d rfl = d

nat-elim : (C : ℕ → Set i) → C z → ((n : ℕ) → C n → C (s n)) → (n : ℕ) → C n
nat-elim C base step z = base
nat-elim C base step (s n) = step n (nat-elim C base step n)

-- Each judgment gets its own interpretation. In particular a conversion
-- must compute an equality of the two carriers before a term can cross it.
Env : Ctx g → Set g
interpret : Ty Γ i → Env Γ → Set i
substitute : Sub Δ Γ → Env Δ → Env Γ
sound : Tm Γ A → (ρ : Env Γ) → interpret A ρ
conversion : {A D : Ty Γ i} → A ≈ D → interpret A ≡ interpret D
computation : {x y : Tm Γ A} → x ≃ y → sound x ≡ sound y

Env ε = ⊤
Env (Γ ▻ A) = Pair (Env Γ) (interpret A)

interpret Empty ρ = ⊥
interpret Unit ρ = ⊤
interpret Nat ρ = ℕ
interpret (U i) ρ = Set i
interpret (El a) ρ = sound a ρ
interpret (Π A B) ρ = (a : interpret A ρ) → interpret B (ρ , a)
interpret (Σ A B) ρ = Pair (interpret A ρ) (λ a → interpret B (ρ , a))
interpret (witness a) ρ = sound a (π₁ ρ) ≡ π₂ ρ
interpret (Id x y) ρ = sound x ρ ≡ sound y ρ
interpret (A [ σ ]) ρ = interpret A (substitute σ ρ)

substitute ident ρ = ρ
substitute wk ρ = π₁ ρ
substitute (σ ∘ τ) ρ = substitute σ (substitute τ ρ)
substitute (extend σ a) ρ = substitute σ ρ , sound a ρ
substitute (single a) ρ = ρ , sound a ρ
substitute (lift σ) ρ = substitute σ (π₁ ρ) , π₂ ρ
substitute (at-id {b = b} p) ρ = (ρ , sound b ρ) , sound p ρ
substitute next ρ = π₁ ρ , s (π₂ ρ)

sound top ρ = π₂ ρ
sound (t ⟨ σ ⟩) ρ = sound t (substitute σ ρ)
sound (cast p t) ρ = transport (cong (λ F → F ρ) (conversion p)) (sound t ρ)
sound (code A) ρ = interpret A ρ
sound (abort e) ρ = absurd (sound e ρ)
sound unit ρ = tt
sound (lam b) ρ = λ a → sound b (ρ , a)
sound (app f a) ρ = sound f ρ (sound a ρ)
sound (pair a b) ρ = sound a ρ , sound b ρ
sound (fst p) ρ = π₁ (sound p ρ)
sound (snd p) ρ = π₂ (sound p ρ)
sound (refl a) ρ = rfl
sound (id-induction C d p) ρ =
  id-elim (λ x q → interpret C ((ρ , x) , q)) (sound d ρ) (sound p ρ)
sound (unit-induction C d u) ρ = sound d ρ
sound zero ρ = z
sound (suc n) ρ = s (sound n ρ)
sound (nat-induction C base step n) ρ =
  nat-elim (λ x → interpret C (ρ , x)) (sound base ρ)
    (λ x h → sound step ((ρ , x) , h)) (sound n ρ)

conversion same = rfl
conversion (rev p) = inverse (conversion p)
conversion (chain p q) = trans (conversion p) (conversion q)
conversion (unfold-witness a) = rfl
conversion decode = rfl
conversion identity = rfl
conversion (subst₂ σ τ) = rfl
conversion (cancel a D) = rfl
conversion (under p σ) = cong (λ F ρ → F (substitute σ ρ)) (conversion p)
conversion (sub-U σ) = rfl
conversion (sub-El σ t) = rfl
conversion (lookup t) = rfl
conversion (sub-Empty σ) = rfl
conversion (sub-Unit σ) = rfl
conversion (sub-Nat σ) = rfl
conversion (sub-Π σ) = rfl
conversion (sub-Σ σ) = rfl
conversion (sub-Id σ) = rfl
conversion (forget-proof D p) = rfl
conversion (sub-next C n h) = rfl
conversion (Π-cong {A = A} p) =
  cong (λ F ρ → (a : interpret A ρ) → F (ρ , a)) (conversion p)
conversion (Σ-cong {A = A} p) =
  cong (λ F ρ → Pair (interpret A ρ) (λ a → F (ρ , a))) (conversion p)
conversion (Id-cong {b = b} {c = c} p q) =
  trans (cong (λ f ρ → f ρ ≡ sound b ρ) (computation p))
        (cong (λ f ρ → sound c ρ ≡ f ρ) (computation q))
conversion (El-cong p) = computation p
conversion (inst B p) = cong (λ f ρ → interpret B (ρ , f ρ)) (computation p)

computation equal = rfl
computation (reverse p) = inverse (computation p)
computation (then-eq p q) = trans (computation p) (computation q)
computation (reindex p σ) = cong (λ f ρ → f (substitute σ ρ)) (computation p)
computation (lam-cong p) = cong (λ f ρ a → f (ρ , a)) (computation p)
computation (app-cong {Γ = Γ} {B = B} p a) =
  cong {Y = (ρ : Env Γ) → interpret B (ρ , sound a ρ)}
    (λ f ρ → f ρ (sound a ρ)) (computation p)
computation (β-var a) = rfl
computation (β-app b a) = rfl
computation (β-fst a b) = rfl
computation (β-snd a b) = rfl
computation (β-id C d) = rfl
computation (β-unit C d) = rfl
computation (β-zero C base step) = rfl
computation (β-suc C base step n) = rfl
