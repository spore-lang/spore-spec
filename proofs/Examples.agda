{-# OPTIONS --safe --without-K --two-level #-}

module Examples where

open import Syntax
open import Model using (sound; Env)
open import Agda.Builtin.Unit using (tt)
open import Agda.Builtin.Equality using (_≡_) renaming (refl to rfl)
open import Agda.Builtin.Nat using () renaming (suc to successor; zero to z)

-- A hypothesis really can supply a term of Empty.
hypothesis : Tm (ε ▻ Empty) Empty
hypothesis = cast (sub-Empty wk) top

-- Both the domain and the value of the identity function are bound in
-- the object language. The universe level is arbitrary.
type-variable : Ty (Γ ▻ U i) i
type-variable = El (cast (sub-U wk) top)

poly-id : Tm Γ (Π (U i) (Π type-variable (type-variable [ wk ])))
poly-id = lam (lam top)

-- The projection of a dependent identity function computes on open terms.
apply-id : (a : Tm Γ A) → Tm Γ A
apply-id {A = A} a = cast (cancel a A) (app (lam top) a)

apply-id-β : (a : Tm Γ A) (ρ : Env Γ) → sound (apply-id a) ρ ≡ sound a ρ
apply-id-β a ρ = rfl

-- A dependent pair containing a small type and an inhabitant of that type.
package : Tm ε (Σ (U lzero) type-variable)
package = pair (code Nat) (cast (rev specialized) (suc zero))
  where
  specialized : type-variable [ single (code Nat) ] ≈ Nat
  specialized = chain (lookup (code Nat)) decode

-- The induction step sees both the predecessor and the induction hypothesis.
copy : Tm Γ Nat → Tm Γ Nat
copy {Γ = Γ} n = cast (sub-Nat (single n)) (nat-induction Nat base step n)
  where
  base : Tm Γ (Nat [ single zero ])
  base = cast (rev (sub-Nat (single zero))) zero
  step : Tm (Γ ▻ Nat ▻ Nat) (Nat [ next ] [ wk ])
  step = cast (rev (chain (under (sub-Nat next) wk) (sub-Nat wk))) (suc (cast (sub-Nat wk) top))

copy-one : sound (copy {Γ = ε} (suc zero)) tt ≡ successor z
copy-one = rfl

-- Definitional equality gives an identity witness by conversion.
-- There is no converse rule reflecting arbitrary witnesses into conversion.
by-computation : {x y : Tm Γ A} → x ≃ y → Tm Γ (Id x y)
by-computation {x = x} p = cast (Id-cong equal p) (refl x)

id-β : {a : Tm Γ A} (C : Ty (Γ ▻ A ▻ witness a) j) (d : Tm Γ (C [ at-id (refl a) ])) →
  Tm Γ (Id (id-induction C d (refl a)) d)
id-β C d = by-computation (β-id C d)

-- Derive transport by weakening a family over the extra proof variable.
move : {a b : Tm Γ A} (D : Ty (Γ ▻ A) j) → Tm Γ (Id a b) →
  Tm Γ (D [ single a ]) → Tm Γ (D [ single b ])
move {a = a} D p x = cast (forget-proof D p)
  (id-induction (D [ wk ]) (cast (rev (forget-proof D (refl a))) x) p)

move-β : (a : Tm Γ A) (D : Ty (Γ ▻ A) j) (x : Tm Γ (D [ single a ])) →
  (ρ : Env Γ) → sound (move D (refl a) x) ρ ≡ sound x ρ
move-β a D x ρ = rfl
