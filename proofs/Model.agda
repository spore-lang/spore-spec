{-# OPTIONS --safe --without-K --two-level #-}

module Model where

open import Syntax
import Effects.Tree as E
import Effects.Rows as Rows
import Effects.Handler as H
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

-- Each judgment gets its own interpretation. In particular a conversion
-- must compute an equality of the two carriers before a term can cross it.
Env : Ctx g → Set g
interpret : Ty Γ i → Env Γ → Set i
substitute : Sub Δ Γ → Env Δ → Env Γ
sound : Tm Γ A → (ρ : Env Γ) → interpret A ρ
evaluate : Program Γ S A → (ρ : Env Γ) → E.Tree S (interpret A ρ)
reply-arm : Arm Γ T X A → (ρ : Env Γ) → E.Tree T (H.Decision T X (interpret A ρ))
conversion : {A D : Ty Γ i} → A ≈ D → interpret A ≡ interpret D
computation : {x y : Tm Γ A} → x ≃ y → sound x ≡ sound y

Env ε = ⊤
Env (Γ ▻ A) = Pair (Env Γ) (interpret A)

interpret Empty ρ = ⊥
interpret Unit ρ = ⊤
interpret Nat ρ = ℕ
interpret Int ρ = I.ℤ
interpret Bool ρ = F.Bool
interpret Str ρ = String
interpret (When b) ρ = P.When (sound b ρ)
interpret (payload X) ρ = X
interpret (response S q) ρ = E.Reply S (sound q ρ)
interpret (Πᵉ S A B) ρ = E.Arrow S (interpret A ρ) (λ a → interpret B (ρ , a))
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
substitute (σ ∘ τ) ρ = substitute σ (substitute τ ρ)
substitute (extend σ a) ρ = substitute σ ρ , sound a ρ
substitute (single a) ρ = ρ , sound a ρ
substitute (lift σ) ρ = substitute σ (π₁ ρ) , π₂ ρ
substitute (at-path {b = b} p) ρ = (ρ , sound b ρ) , sound p ρ
substitute (at-id {b = b} p) ρ = (ρ , sound b ρ) , sound p ρ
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
sound (t ⟨ σ ⟩) ρ = sound t (substitute σ ρ)
sound (cast p t) ρ = transport (cong (λ F → F ρ) (conversion p)) (sound t ρ)
sound (literal a) ρ = a
sound (function body) ρ = λ a → evaluate body (ρ , a)
sound (discharge p) ρ = E.run (evaluate p ρ)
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
sound (either-induction C l r t) ρ =
  either-elim (λ v → interpret C (ρ , v)) (λ x → sound l (ρ , x))
              (λ y → sound r (ρ , y)) (sound t ρ)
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
sound (bool-induction C f t b) ρ =
  P.elim (λ x → interpret C (ρ , x)) (sound f ρ) (sound t ρ) (sound b ρ)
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

evaluate (return a) ρ = E.done (sound a ρ)
evaluate (perform S q) ρ = E.request S (sound q ρ)
evaluate (invoke f a) ρ = sound f ρ (sound a ρ)
evaluate (let-in t b) ρ = evaluate t ρ E.>>= λ x → evaluate b (ρ , x)
evaluate (save-index t b) ρ = E.save (evaluate t ρ) λ x → evaluate b (ρ , x)
evaluate (widen r t) ρ = Rows.widen r (evaluate t ρ)
evaluate (rebase t σ) ρ = evaluate t (substitute σ ρ)
evaluate (convert e t) ρ =
  transport (cong (λ F → E.Tree _ (F ρ)) (conversion e)) (evaluate t ρ)
evaluate (handle p ret arms) ρ =
  H.handle (λ x → evaluate ret (ρ , x)) (λ c → reply-arm (arms c) ρ) (evaluate p ρ)

reply-arm (abandon p) ρ = evaluate p ρ E.>>= λ b → E.done (H.stop b)
reply-arm (resume r post) ρ = E.done (H.resume (sound r ρ) (λ x → evaluate post (ρ , x)))
reply-arm (before q k) ρ = E.ask q (λ r → reply-arm (k r) ρ)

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
conversion (sub-U σ) = rfl
conversion (sub-El σ t) = rfl
conversion (lookup t) = rfl
conversion (sub-Empty σ) = rfl
conversion (sub-Unit σ) = rfl
conversion (sub-payload σ) = rfl
conversion (sub-response σ q) = rfl
conversion (known-response q) = rfl
conversion (sub-arrow σ) = rfl
conversion (sub-Either σ) = rfl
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
conversion (Π-cong {A = A} p) =
  cong (λ F ρ → (a : interpret A ρ) → F (ρ , a)) (conversion p)
conversion (Σ-cong {A = A} p) =
  cong (λ F ρ → Pair (interpret A ρ) (λ a → F (ρ , a))) (conversion p)
conversion (Path-cong {R = R} {b = b} {c = c} p q) =
  trans (cong (λ f ρ → Rules.Path R (f ρ) (sound b ρ)) (computation p))
        (cong (λ f ρ → Rules.Path R (sound c ρ) (f ρ)) (computation q))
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
computation (β-return a) = rfl
computation (β-invoke body a) = rfl
computation (β-apply-top t) = rfl
computation (β-id-to-path a) = rfl
computation (β-id C d) = rfl
computation (β-unit C d) = rfl
computation (η-unit x) = rfl
computation (η-pair p) = rfl
computation (η-function f) = rfl
computation β-digit-zero = rfl
computation (β-left C l r a) = rfl
computation (β-right C l r b) = rfl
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
