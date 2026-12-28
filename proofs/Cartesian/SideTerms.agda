{-# OPTIONS --safe --without-K #-}

-- A small syntax for the residual dimension dependence of an
-- ordinary term. A symbol can stand for an open term of higher type.
-- Only the *names* have decidable equality.
module Cartesian.SideTerms where

open import Foundation
open import Cartesian.Faces using (Dim; var; end; act-dim; _·_; _+ᵈ_; bound; free; merge; lift; embed)
open import Cartesian.Decision using (Decide; decided)
open import Cartesian.Uniform using (World; world; env; _⇒_; base; ren; fresh; move)
open import Cartesian.FaceCases using (Stable)

record Symbols : Set₁ where
  field
    Sort : Set
    Vertex Edge Op : Sort → Set
    ends : ∀ {A} → Edge A → Bool → Vertex A
    dom arg : ∀ {A} → Op A → Sort
    vertex? : ∀ {A} → Decide (Vertex A)
    edge? : ∀ {A} → Decide (Edge A)
    op? : ∀ {A} → Decide (Op A)

private
  variable
    X Y Z V : Set

-- Injectivity over a discrete index. No such lemma is used for
-- the elements, terms or paths interpreting the signature.
inject : ∀ {I : Set} {D : I → Set} {i} {a b : D i} → Decide I →
    _≡_ {A = Σ I D} (i , a) (i , b) → a ≡ b
inject {D = D} {a = a} d p = trans (cong (λ e → subst D e a)
    (decided d refl (cong fst p))) (second p)
    where
      second : ∀ {x y : Σ _ D} (q : x ≡ y) → subst D (cong fst q) (snd x) ≡ snd y
      second refl = refl

module Syntax (S : Symbols) where
  open Symbols S public
  private
    variable
      A : Sort

  -- Opaque pure operations are allowed to combine two different
  -- inputs, each with its own dimension dependence.
  data Normal (X : Set) (A : Sort) : Set where
    atom : Vertex A → Normal X A
    neutral : Edge A → X → Normal X A
    node : (f : Op A) → Normal X (dom f) → Normal X (arg f) → Normal X A

  project : Edge A → Dim X → Normal X A
  project e (end b) = atom (ends e b)
  project e (var x) = neutral e x

  private
    args : ∀ {X A} (f : Op A) {a c : Normal X (dom f)} {b d : Normal X (arg f)} →
           node f a b ≡ node f c d → (a ≡ c) × (b ≡ d)
    args {X} {A} f {a} {c} {b} {d} p = cong fst h , cong snd h
      where
        D = λ (g : Op A) → Normal X (dom g) × Normal X (arg g)
        parts : Normal X A → Σ (Op A) D
        parts (node g x y) = g , x , y
        parts _ = f , a , b
        h : (a , b) ≡ (c , d)
        h = inject {D = D} op? (cong parts p)

  compare : Decide X → Decide (Normal X A)
  compare dx (atom a) (atom b) with vertex? a b
  ... | yes p = yes (cong atom p)
  ... | no n = no λ e → n (cong (λ { (atom x) → x ; _ → a }) e)
  compare dx (atom _) (neutral _ _) = no λ ()
  compare dx (atom _) (node _ _ _) = no λ ()
  compare dx (neutral _ _) (atom _) = no λ ()
  compare dx (neutral p x) (neutral q y) with edge? p q | dx x y
  ... | yes h | yes k = yes (cong₂ neutral h k)
  ... | no n | _ = no λ e → n (cong (λ { (neutral f _) → f ; _ → p }) e)
  ... | _ | no n = no λ e → n (cong (λ { (neutral _ i) → i ; _ → x }) e)
  compare dx (neutral _ _) (node _ _ _) = no λ ()
  compare dx (node _ _ _) (atom _) = no λ ()
  compare dx (node _ _ _) (neutral _ _) = no λ ()
  compare dx (node f a b) (node g c d) with op? f g
  ... | no n = no λ e → n (cong (λ { (node x _ _) → x ; _ → f }) e)
  ... | yes refl with compare dx a c | compare dx b d
  ...   | yes h | yes k = yes (cong₂ (node f) h k)
  ...   | no n | _ = no λ e → n (fst (args f e))
  ...   | _ | no n = no λ e → n (snd (args f e))

  sub : (X → Dim Y) → Normal X A → Normal Y A
  sub σ (atom a) = atom a
  sub σ (neutral e x) = project e (σ x)
  sub σ (node f a b) = node f (sub σ a) (sub σ b)

  sub-project : ∀ (σ : X → Dim Y) (e : Edge A) r →
    sub σ (project e r) ≡ project e (act-dim σ r)
  sub-project σ e (end _) = refl
  sub-project σ e (var _) = refl

  -- One lemma covers composition and pointwise changes of
  -- substitution. The diagram may identify or forget names.
  move-term : ∀ {w v : World X} (f : w ⇒ v) (a : Normal X A) →
    sub (ren f) (sub (env w) a) ≡ sub (env v) a
  move-term f (atom _) = refl
  move-term {w = w} f (neutral e x) =
    trans (sub-project (ren f) e (env w x)) (cong (project e) (base f x))
  move-term f (node g a b) = cong₂ (node g) (move-term f a) (move-term f b)

  comp : (ρ : Y → Dim Z) (σ : X → Dim Y) (a : Normal X A) →
         sub ρ (sub σ a) ≡ sub (ρ · σ) a
  comp {Y} {Z} ρ σ = move-term {w = world Y σ} {world Z (ρ · σ)} (move ρ λ _ → refl)

  unit : (a : Normal X A) → sub var a ≡ a
  unit (atom _) = refl
  unit (neutral _ _) = refl
  unit (node f a b) = cong₂ (node f) (unit a) (unit b)

  resp : {σ ρ : X → Dim Y} → (∀ x → σ x ≡ ρ x) →
         (a : Normal X A) → sub σ a ≡ sub ρ a
  resp p (atom _) = refl
  resp p (neutral e x) = cong (project e) (p x)
  resp p (node f a b) = cong₂ (node f) (resp p a) (resp p b)

  -- Compare a side with its cap after substituting the source,
  -- and compare two sides with a genuinely fresh filling name.
  Line = λ X → Normal (⊤ +ᵈ X)

  insert : Dim X → ⊤ +ᵈ X → Dim X
  insert r = merge (λ _ → r) var

  at : Dim X → Line X A → Normal X A
  at r = sub (insert r)

  change : (X → Dim Y) → Line X A → Line Y A
  change σ = sub (lift σ)

  specialize-line : (σ : X → Dim Y) (t : Dim Y) (a : Line X A) →
    at t (change σ a) ≡ sub (merge (λ _ → t) σ) a
  specialize-line σ t a = trans (comp (insert t) (lift σ) a) (resp square a)
    where
      square : ∀ x → (insert t · lift σ) x ≡ merge (λ _ → t) σ x
      square (bound _) = refl
      square (free x) with σ x
      ... | end _ = refl
      ... | var _ = refl

  insert-square : ∀ (σ : X → Dim Y) r → ∀ x →
    (σ · insert r) x ≡ (insert (act-dim σ r) · lift σ) x
  insert-square σ r (bound _) = refl
  insert-square σ r (free x) with σ x
  ... | end _ = refl
  ... | var _ = refl

  project-at : (σ : X → Dim Y) (r : Dim X) (a : Line X A) →
    sub σ (at r a) ≡ at (act-dim σ r) (change σ a)
  project-at σ r a = trans (comp σ (insert r) a)
    (trans (resp (insert-square σ r) a) (sym (comp (insert (act-dim σ r)) (lift σ) a)))

  change-comp : (ρ : Y → Dim Z) (σ : X → Dim Y) (a : Line X A) →
    change ρ (change σ a) ≡ change (ρ · σ) a
  change-comp ρ σ a = trans (comp (lift ρ) (lift σ) a) (resp square a)
    where
      square : ∀ x → (lift ρ · lift σ) x ≡ lift {I = ⊤} (ρ · σ) x
      square (bound _) = refl
      square (free x) with σ x
      ... | end _ = refl
      ... | var _ = refl

  Same : Normal X A → Normal X A → World X → Set
  Same a b w = sub (env w) a ≡ sub (env w) b

  stable : (a b : Normal X A) → Stable (Same a b)
  stable a b f e = trans (sym (move-term f a)) (trans (cong (sub (ren f)) e) (move-term f b))

  Along : Line X A → Line X A → World X → Set
  Along a b w = change (env w) a ≡ change (env w) b

  extend : ∀ {w v : World X} → w ⇒ v → fresh w ⇒ fresh v
  extend {w = w} {v} f = move (lift (ren f)) proof
    where
      proof : ∀ x → act-dim (lift (ren f)) (env (fresh w) x) ≡ env (fresh v) x
      proof x = trans (left (env w x)) (cong embed (base f x))
        where
          left : ∀ r → act-dim (lift {I = ⊤} (ren f)) (embed r) ≡ embed (act-dim (ren f) r)
          left (end _) = refl
          left (var _) = refl

  along : (a b : Line X A) → Stable (Along a b)
  along a b {w} {v} f e = stable a b {world _ (lift (env w))} {world _ (lift (env v))}
    (move (lift (ren f)) λ { (bound _) → refl ; (free x) → base (extend f) x }) e
