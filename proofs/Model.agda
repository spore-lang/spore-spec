{-# OPTIONS --safe --without-K --two-level #-}

module Model where

open import Syntax
open import Agda.Builtin.Equality using (_≡_) renaming (refl to rfl)
open import Agda.Builtin.Sigma using (_,_) renaming (Σ to Pair; fst to π₁; snd to π₂)
open import Agda.Builtin.Nat using () renaming (Nat to ℕ; zero to z; suc to s)
open import Agda.Builtin.Unit using (⊤; tt)

open import Foundation public using (⊥)
import Foundation as F
open import PathRules using (module Rules; module Derived)
import Data.Induction as Ind
import Arithmetic.Integer as I
import Arithmetic.Euclidean as D
import Arithmetic.Primitive as P
open import Agda.Builtin.String using (String; primStringEquality)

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

either-elim : {X : Set i} {Y : Set j} (C : X F.⊎ Y → Set k) →
              ((x : X) → C (F.inl x)) → ((y : Y) → C (F.inr y)) → (v : X F.⊎ Y) → C v
either-elim C l r (F.inl x) = l x
either-elim C l r (F.inr y) = r y

-- Transporting the empty list along a change of element family.
private
  nil-conversion : ∀ {E : Set g} {A B : E → Set i} (q : A ≡ B) →
    _≡_ {A = (ρ : E) → F.List (B ρ)}
      (λ ρ → transport (cong (λ (T : E → Set i) → T ρ)
        (cong (λ (T : E → Set i) ρ → F.List (T ρ)) q)) F.[]) (λ _ → F.[])
  nil-conversion rfl = rfl

  change : {E : Set g} {A B : E → Set i} (p : A ≡ B) → ((ρ : E) → A ρ) → (ρ : E) → B ρ
  change p f ρ = transport (cong (λ F → F ρ) p) (f ρ)

  item-change : ∀ {E : Set g} {A B : E → Set i} (p : A ≡ B)
    (x : (ρ : E) → A ρ) (xs : (ρ : E) → F.List (A ρ)) →
    let q = cong (λ (T : E → Set i) ρ → F.List (T ρ)) p
    in change q (λ ρ → x ρ F.∷ xs ρ) ≡ (λ ρ → change p x ρ F.∷ change q xs ρ)
  item-change rfl x xs = rfl

  change-twice : ∀ {E : Set g} {A B C : E → Set i} (p : A ≡ B) (q : B ≡ C)
    (f : (ρ : E) → A ρ) → change (trans p q) f ≡ change q (change p f)
  change-twice rfl rfl f = rfl

  change-back : ∀ {E : Set g} {A B : E → Set i} (p : A ≡ B)
    (f : (ρ : E) → B ρ) → change p (change (inverse p) f) ≡ f
  change-back rfl f = rfl

  entry-change : {X : Set} {E : Set g} (C : X → E → Set i)
    (t : (x : X) (ρ : E) → C x ρ) {x y : X} (e : x ≡ y) →
    change (cong C e) (t x) ≡ t y
  entry-change C t rfl = rfl

  argument-change : ∀ {g i j} {E : Set g} {A : E → Set i}
    (B : (ρ : E) → A ρ → Set j) (f : (ρ : E) (x : A ρ) → B ρ x)
    {x y : (ρ : E) → A ρ} (e : x ≡ y) →
    change (cong (λ u ρ → B ρ (u ρ)) e) (λ ρ → f ρ (x ρ)) ≡ (λ ρ → f ρ (y ρ))
  argument-change B f rfl = rfl

  refl-change : {E : Set g} {A : E → Set i} {x y : (ρ : E) → A ρ} (e : x ≡ y) →
    change (trans (cong (λ f ρ → f ρ ≡ x ρ) e)
                  (cong (λ f ρ → y ρ ≡ f ρ) e)) (λ _ → rfl) ≡ (λ _ → rfl)
  refl-change rfl = rfl

  id-conversion : ∀ {E : Set g} {A B : E → Set i} (p : A ≡ B) (a b : (ρ : E) → A ρ) →
    _≡_ {A = E → Set i} (λ ρ → a ρ ≡ b ρ)
      (λ ρ → transport (cong (λ F → F ρ) p) (a ρ) ≡ transport (cong (λ F → F ρ) p) (b ρ))
  id-conversion rfl a b = rfl

  refl-cast-change : ∀ {E : Set g} {A B : E → Set i} (p : A ≡ B) (a : (ρ : E) → A ρ) →
    change (inverse (id-conversion p a a)) (λ _ → rfl) ≡ (λ _ → rfl)
  refl-cast-change rfl a = rfl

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
Env (block Γ _ fields) = Pair (Env Γ) (λ ρ → ∀ x → interpret (fields x) ρ)

interpret Empty ρ = ⊥
interpret Unit ρ = ⊤
interpret Nat ρ = ℕ
interpret Int ρ = I.ℤ
interpret Bool ρ = F.Bool
interpret Str ρ = String
interpret (When b) ρ = P.When (sound b ρ)
interpret (payload X) ρ = X
interpret (field-type P v) ρ = P (sound v ρ)
interpret (U i) ρ = Set i
interpret (El a) ρ = sound a ρ
interpret (Either A D) ρ = interpret A ρ F.⊎ interpret D ρ
interpret (List A) ρ = F.List (interpret A ρ)
interpret (W A B) ρ = Ind.W (interpret A ρ) (λ a → interpret B (ρ , a))
interpret (children A B) ρ =
  interpret B ρ → Ind.W (interpret A (π₁ ρ)) (λ a → interpret B (π₁ ρ , a))
interpret (hypotheses {B = B} C) ((ρ , a) , f) =
  (x : interpret B (ρ , a)) → interpret C (ρ , f x)
interpret (Π A B) ρ = (a : interpret A ρ) → interpret B (ρ , a)
interpret (Σ A B) ρ = Pair (interpret A ρ) (λ a → interpret B (ρ , a))
interpret (witness a) ρ = sound a (π₁ ρ) ≡ π₂ ρ
interpret (Path R x y) ρ = Rules.Path R (sound x ρ) (sound y ρ)
interpret (paths R a) ρ = Rules.Path R (sound a (π₁ ρ)) (π₂ ρ)
interpret (Id x y) ρ = sound x ρ ≡ sound y ρ
interpret (A [ σ ]) ρ = interpret A (substitute σ ρ)

substitute ident ρ = ρ
substitute wk ρ = π₁ ρ
substitute drop-block ρ = π₁ ρ
substitute (supply σ xs) ρ = substitute σ ρ , λ x → sound (xs x) ρ
substitute (σ ∘ τ) ρ = substitute σ (substitute τ ρ)
substitute (extend σ a) ρ = substitute σ ρ , sound a ρ
substitute (single a) ρ = ρ , sound a ρ
substitute (lift σ) ρ = substitute σ (π₁ ρ) , π₂ ρ
substitute (at-path {b = b} p) ρ = (ρ , sound b ρ) , sound p ρ
substitute (at-id {b = b} p) ρ = (ρ , sound b ρ) , sound p ρ
substitute (at-pair A B) ((ρ , a) , b) = ρ , (a , b)
substitute (unpair A B) (ρ , (a , b)) = (ρ , a) , b
substitute (exchange A D) ((ρ , a) , b) = (ρ , b) , a
substitute (at-left D) (ρ , x) = ρ , F.inl x
substitute (at-right A) (ρ , y) = ρ , F.inr y
substitute (at-item C) (((ρ , xs) , x) , ih) = ρ , x F.∷ xs
substitute (item-args C x xs ih) ρ = ((ρ , sound xs ρ) , sound x ρ) , sound ih ρ
substitute (at-sup C) (((ρ , a) , f) , ih) = ρ , Ind.sup a f
substitute at-child (((ρ , a) , f) , b) = ρ , f b
substitute (sup-args C step a f) ρ =
  ((ρ , sound a ρ) , sound f ρ) ,
  (λ b → Ind.w-elim (λ v → interpret C (ρ , v))
           (λ l g ih → sound step (((ρ , l) , g) , ih)) (sound f ρ b))
substitute (at-sign sign) ρ = π₁ ρ , sign (π₂ ρ)
substitute next ρ = π₁ ρ , s (π₂ ρ)

sound top ρ = π₂ ρ
sound (slot x) ρ = π₂ ρ x
sound (t ⟨ σ ⟩) ρ = sound t (substitute σ ρ)
sound (cast p t) ρ = transport (cong (λ F → F ρ) (conversion p)) (sound t ρ)
sound (literal a) ρ = a
sound (field-value f v) ρ = f (sound v ρ)
sound (code A) ρ = interpret A ρ
sound (abort e) ρ = absurd (sound e ρ)
sound unit ρ = tt
sound (lam b) ρ = λ a → sound b (ρ , a)
sound (app f a) ρ = sound f ρ (sound a ρ)
sound (pair a b) ρ = sound a ρ , sound b ρ
sound (fst p) ρ = π₁ (sound p ρ)
sound (snd p) ρ = π₂ (sound p ρ)
sound (apply-top f) (ρ , a) = sound f ρ a
sound (path-refl {R = R} a) ρ = Rules.constant R (sound a ρ)
sound (path-induction {R = R} C d p) ρ = Rules.induction R
  (λ x q → interpret C ((ρ , x) , q)) (sound d ρ) (sound p ρ)
sound (path-induction-refl {R = R} C d) ρ = Rules.induction-refl R
  (λ x q → interpret C ((ρ , x) , q)) (sound d ρ)
sound (path-transport {R = R} D p v) ρ =
  Rules.transport R (λ a → interpret D (ρ , a)) (sound p ρ) (sound v ρ)
sound (path-transport-refl {R = R} D v) ρ =
  Rules.transport-refl R (λ a → interpret D (ρ , a)) (sound v ρ)
sound (id-to-path {R = R} p) ρ = Derived.id-to-path R (sound p ρ)
sound (path-to-id {R = R} p) ρ = Derived.path-to-id R (sound p ρ)
sound (id-round {R = R} p) ρ = Derived.round-id R (sound p ρ)
sound (path-round {R = R} p) ρ = Derived.round-path R (sound p ρ)
sound (function-path {B = B} {R = R} {f} {h} p) ρ =
  Rules.function R {B = λ x → interpret B (ρ , x)} {sound f ρ} {sound h ρ} (λ a → sound p (ρ , a))
sound (refl a) ρ = rfl
sound (id-induction C d p) ρ =
  id-elim (λ x q → interpret C ((ρ , x) , q)) (sound d ρ) (sound p ρ)
sound (unit-induction C d u) ρ = sound d ρ
sound (left x) ρ = F.inl (sound x ρ)
sound (right y) ρ = F.inr (sound y ρ)
sound (either-body C l r) (ρ , v) =
  either-elim (λ v → interpret C (ρ , v)) (λ x → sound l (ρ , x))
              (λ y → sound r (ρ , y)) v
sound nil ρ = F.[]
sound (item x xs) ρ = sound x ρ F.∷ sound xs ρ
sound (list-induction C base step xs) ρ =
  Ind.list-elim (λ v → interpret C (ρ , v)) (sound base ρ)
    (λ x v ih → sound step (((ρ , v) , x) , ih)) (sound xs ρ)
sound (sup a f) ρ = Ind.sup (sound a ρ) (sound f ρ)
sound (w-induction C step t) ρ =
  Ind.w-elim (λ v → interpret C (ρ , v))
    (λ a f ih → sound step (((ρ , a) , f) , ih)) (sound t ρ)
sound (bit b) ρ = b
sound (text str) ρ = str
sound (same-text x y) ρ = primStringEquality (sound x ρ) (sound y ρ)
sound (bool-body C f t) (ρ , b) =
  P.elim (λ x → interpret C (ρ , x)) (sound f ρ) (sound t ρ) b
sound (digits n) ρ = n
sound (integer n) ρ = n
sound (of-nat n) ρ = I.pos (sound n ρ)
sound (neg-succ n) ρ = I.neg (sound n ρ)
sound (int-induction C p q x) ρ =
  I.induction (λ x → interpret C (ρ , x)) (λ n → sound p (ρ , n))
    (λ n → sound q (ρ , n)) (sound x ρ)
sound (nat-plus a b) ρ = I.plus (sound a ρ) (sound b ρ)
sound (difference a b) ρ = I.difference (sound a ρ) (sound b ρ)
sound (nat-le a b) ρ = I.leNat (sound a ρ) (sound b ρ)
sound (add x y) ρ = sound x ρ I.+ℤ sound y ρ
sound (le x y) ρ = I.le (sound x ρ) (sound y ρ)
sound (nonzero x) ρ = D.is-nonzero (sound x ρ)
sound (divmod op x y p) ρ = P.compute op (sound x ρ) (sound y ρ) (sound p ρ)
sound zero ρ = z
sound (suc n) ρ = s (sound n ρ)
sound (nat-induction C base step n) ρ =
  nat-elim (λ x → interpret C (ρ , x)) (sound base ρ)
    (λ x h → sound step ((ρ , x) , h)) (sound n ρ)

conversion same = rfl
conversion (rev p) = inverse (conversion p)
conversion (chain p q) = trans (conversion p) (conversion q)
conversion (unfold-paths a) = rfl
conversion (unfold-witness a) = rfl
conversion decode = rfl
conversion identity = rfl
conversion (subst₂ σ τ) = rfl
conversion (cancel a D) = rfl
conversion (under p σ) = cong (λ F ρ → F (substitute σ ρ)) (conversion p)
conversion (extend-at σ a) = rfl
conversion (extend-wk σ a D) = rfl
conversion (supply-drop σ xs D) = rfl
conversion (sub-U σ) = rfl
conversion (sub-El σ t) = rfl
conversion (lookup-extend σ t) = rfl
conversion (lookup t) = rfl
conversion (sub-Empty σ) = rfl
conversion (sub-Unit σ) = rfl
conversion (unit-split C) = rfl
conversion (sub-payload σ) = rfl
conversion (field-list P v) = rfl
conversion (field-id f g v) = rfl
conversion (sub-Either σ) = rfl
conversion (sub-pair C) = rfl
conversion (sub-fields D) = rfl
conversion (sub-exchange C) = rfl
conversion (sub-components C a b) = rfl
conversion (sub-left C a) = rfl
conversion (sub-right C b) = rfl
conversion (sub-List σ) = rfl
conversion (sub-W σ) = rfl
conversion (sub-item C x xs ih) = rfl
conversion (unfold-children a) = rfl
conversion (unfold-hypotheses C) = rfl
conversion (sub-sup C step a f) = rfl
conversion (sub-Int σ) = rfl
conversion (sub-Bool σ) = rfl
conversion (sub-Str σ) = rfl
conversion (sub-When σ b) = rfl
conversion (when-literal d) = rfl
conversion when-true = rfl
conversion when-false = rfl
conversion (when-cong p) = cong (λ f ρ → P.When (f ρ)) (computation p)
conversion (at-pos C n) = rfl
conversion (at-neg C n) = rfl
conversion (eta-split B) = rfl
conversion (sub-Nat σ) = rfl
conversion (sub-Π σ) = rfl
conversion (sub-Σ σ) = rfl
conversion (sub-Path σ) = rfl
conversion (sub-Id σ) = rfl
conversion (forget-proof D p) = rfl
conversion (sub-next C n h) = rfl
conversion (List-cong p) = cong (λ F ρ → F.List (F ρ)) (conversion p)
conversion (Π-cong {A = A} p) =
  cong (λ F ρ → (a : interpret A ρ) → F (ρ , a)) (conversion p)
conversion (Σ-cong {A = A} p) =
  cong (λ F ρ → Pair (interpret A ρ) (λ a → F (ρ , a))) (conversion p)
conversion (Path-cong {R = R} {b = b} {c = c} p q) =
  trans (cong (λ f ρ → Rules.Path R (f ρ) (sound b ρ)) (computation p))
        (cong (λ f ρ → Rules.Path R (sound c ρ) (f ρ)) (computation q))
conversion (Id-cast p {a} {b}) = id-conversion (conversion p) (sound a) (sound b)
conversion (Id-cong {b = b} {c = c} p q) =
  trans (cong (λ f ρ → f ρ ≡ sound b ρ) (computation p))
        (cong (λ f ρ → sound c ρ ≡ f ρ) (computation q))
conversion (El-cong p) = computation p
conversion (at-key d C e) = cong (λ k → interpret (C k)) e
conversion (inst B p) = cong (λ f ρ → interpret B (ρ , f ρ)) (computation p)

computation equal = rfl
computation (reverse p) = inverse (computation p)
computation (then-eq p q) = trans (computation p) (computation q)
computation (reindex p σ) = cong (λ f ρ → f (substitute σ ρ)) (computation p)
computation (cast-cong {Γ = Γ} {D = D} p q) =
  cong {Y = (ρ : Env Γ) → interpret D ρ}
    (λ f ρ → transport (cong (λ F → F ρ) (conversion p)) (f ρ)) (computation q)
computation (field-nil P v) = rfl
computation (field-item P f fs v) = rfl
computation (field-refl f v) = rfl
computation (code-cong p) = conversion p
computation (refl-cast p x) = refl-cast-change (conversion p) (sound x)
computation (refl-cong e) = refl-change (computation e)
computation (at-entry d {C} t e) = entry-change (λ k → interpret (C k)) (λ k → sound (t k)) e
computation (same-index d {x} {y} t p q) =
  cong (λ i → sound (t i)) (F.DecidableEquality.paths _ d x y p q)
computation (cast-chain p q x) = change-twice (conversion p) (conversion q) (sound x)
computation (cast-back p x) = change-back (conversion p) (sound x)
computation (sub-nil σ) = rfl
computation (cast-nil p) = nil-conversion (conversion p)
computation (cast-item p x xs) = item-change (conversion p) (sound x) (sound xs)
computation (item-cong p q) = F.cong₂ (λ f g ρ → f ρ F.∷ g ρ) (computation p) (computation q)
computation (lam-cong p) = cong (λ f ρ a → f (ρ , a)) (computation p)
computation (app-cong {Γ = Γ} {B = B} p a) =
  cong {Y = (ρ : Env Γ) → interpret B (ρ , sound a ρ)}
    (λ f ρ → f ρ (sound a ρ)) (computation p)
computation (apply-top-cong {Γ = Γ} {A = A} {B = B} p) =
  cong {Y = (ρ : Env (Γ ▻ A)) → interpret B ρ}
    (λ f ρ → f (π₁ ρ) (π₂ ρ)) (computation p)
computation (argument-cong {B = B} f e) =
  argument-change (λ ρ a → interpret B (ρ , a)) (sound f) (computation e)
computation (sub-lam σ b) = rfl
computation (sub-body σ b a) = rfl
computation (sub-top σ a) = rfl
computation (sub-slot σ xs x) = rfl
computation (sub-wk σ a b) = rfl
computation (β-var a) = rfl
computation (β-app b a) = rfl
computation (β-fst a b) = rfl
computation (β-snd a b) = rfl
computation (β-apply-top t) = rfl
computation (β-id-to-path a) = rfl
computation (β-id C d) = rfl
computation (β-unit C d) = rfl
computation (η-unit x) = rfl
computation (η-pair p) = rfl
computation (η-function f) = rfl
computation β-digit-zero = rfl
computation (β-left-open C l r) = rfl
computation (β-right-open C l r) = rfl
computation (sub-left-term t a) = rfl
computation (sub-right-term t b) = rfl
computation (β-nil C base step) = rfl
computation (β-item C base step x xs) = rfl
computation (β-sup C step a f) = rfl
computation (β-false C f t) = rfl
computation (β-true C f t) = rfl
computation (β-pos C p q n) = rfl
computation (β-neg C p q n) = rfl
computation (β-plus-zero a) = rfl
computation (β-plus-suc a b) = rfl
computation (β-le-zero b) = rfl
computation (β-le-suc-zero a) = rfl
computation (β-le-suc a b) = rfl
computation (β-diff-pos a) = rfl
computation (β-diff-neg b) = rfl
computation (β-diff-suc a b) = rfl
computation (β-add-pp a b) = rfl
computation (β-add-pn a b) = rfl
computation (β-add-np a b) = rfl
computation (β-add-nn a b) = rfl
computation (β-le-pp a b) = rfl
computation (β-le-pn a b) = rfl
computation (β-le-np a b) = rfl
computation (β-le-nn a b) = rfl
computation (β-string x y) = rfl
computation (β-digit-next n) = rfl
computation (β-positive n) = rfl
computation (β-negative n) = rfl
computation (β-add x y) = rfl
computation (β-le x y) = rfl
computation (β-divmod op x y p) = rfl
computation (β-test y) = rfl
computation (β-nonzero y) = rfl
computation (β-zero C base step) = rfl
computation (β-suc C base step n) = rfl
