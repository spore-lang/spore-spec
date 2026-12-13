{-# OPTIONS --safe --without-K #-}

module Syntax where

open import Agda.Primitive public using (Level; lzero; lsuc; _⊔_; Setω)

infixl 5 _▻_
infixl 8 _[_] _⟨_⟩
infix 4 _≈_ _≃_

-- Intrinsically typed syntax. The context index bounds the levels of its
-- entries. Sub Δ Γ supplies one term in Δ for each variable of Γ.
data Ctx : Level → Setω
data Ty : ∀ {g} → Ctx g → Level → Setω
data Tm : ∀ {g i} (Γ : Ctx g) → Ty Γ i → Setω
data Sub : ∀ {d g} → Ctx d → Ctx g → Setω
data _≈_ : ∀ {g i} {Γ : Ctx g} → Ty Γ i → Ty Γ i → Setω
data _≃_ : ∀ {g i} {Γ : Ctx g} {A : Ty Γ i} → Tm Γ A → Tm Γ A → Setω

variable
  g d e i j k : Level
  Γ : Ctx g
  Δ : Ctx d
  Θ : Ctx e
  A : Ty Γ i

data Ctx where
  ε : Ctx lzero
  _▻_ : (Γ : Ctx g) → Ty Γ i → Ctx (g ⊔ i)

variable
  B : Ty (Γ ▻ A) j

data Ty where
  Empty Unit Nat : Ty Γ lzero
  U : (i : Level) → Ty Γ (lsuc i)
  El : Tm Γ (U i) → Ty Γ i
  Π Σ : (A : Ty Γ i) → Ty (Γ ▻ A) j → Ty Γ (i ⊔ j)
  Id : {A : Ty Γ i} → Tm Γ A → Tm Γ A → Ty Γ i
  _[_] : Ty Γ i → Sub Δ Γ → Ty Δ i
  -- In Γ,x:A, the family of witnesses from the fixed endpoint a to x.
  witness : {A : Ty Γ i} → Tm Γ A → Ty (Γ ▻ A) i

data Sub where
  ident : Sub Γ Γ
  wk : Sub (Γ ▻ A) Γ
  _∘_ : Sub Δ Γ → Sub Θ Δ → Sub Θ Γ
  extend : (σ : Sub Δ Γ) → Tm Δ (A [ σ ]) → Sub Δ (Γ ▻ A)
  lift : (σ : Sub Δ Γ) → Sub (Δ ▻ A [ σ ]) (Γ ▻ A)
  single : Tm Γ A → Sub Γ (Γ ▻ A)
  at-id : {a b : Tm Γ A} → Tm Γ (Id a b) → Sub Γ (Γ ▻ A ▻ witness a)
  next : Sub (Γ ▻ Nat) (Γ ▻ Nat)

data Tm where
  top : Tm (Γ ▻ A) (A [ wk ])
  _⟨_⟩ : Tm Γ A → (σ : Sub Δ Γ) → Tm Δ (A [ σ ])
  cast : {A D : Ty Γ i} → A ≈ D → Tm Γ A → Tm Γ D
  code : Ty Γ i → Tm Γ (U i)
  abort : Tm Γ Empty → Tm Γ A
  unit : Tm Γ Unit
  lam : Tm (Γ ▻ A) B → Tm Γ (Π A B)
  app : Tm Γ (Π A B) → (a : Tm Γ A) → Tm Γ (B [ single a ])
  pair : (a : Tm Γ A) → Tm Γ (B [ single a ]) → Tm Γ (Σ A B)
  fst : Tm Γ (Σ A B) → Tm Γ A
  snd : (p : Tm Γ (Σ A B)) → Tm Γ (B [ single (fst p) ])
  refl : (a : Tm Γ A) → Tm Γ (Id a a)
  id-induction : {a b : Tm Γ A} (C : Ty (Γ ▻ A ▻ witness a) j) →
    Tm Γ (C [ at-id (refl a) ]) → (p : Tm Γ (Id a b)) → Tm Γ (C [ at-id p ])
  unit-induction : (C : Ty (Γ ▻ Unit) j) → Tm Γ (C [ single unit ]) →
    (u : Tm Γ Unit) → Tm Γ (C [ single u ])
  zero : Tm Γ Nat
  suc : Tm Γ Nat → Tm Γ Nat

  nat-induction : (C : Ty (Γ ▻ Nat) j) → Tm Γ (C [ single zero ]) →
    Tm (Γ ▻ Nat ▻ C) (C [ next ] [ wk ]) → (n : Tm Γ Nat) → Tm Γ (C [ single n ])

data _≈_ where
  same : A ≈ A
  rev : {A D : Ty Γ i} → A ≈ D → D ≈ A
  chain : {A D E : Ty Γ i} → A ≈ D → D ≈ E → A ≈ E
  unfold-witness : (a : Tm Γ A) → witness a ≈ Id (a ⟨ wk ⟩) top
  decode : El (code A) ≈ A
  identity : A [ ident ] ≈ A
  subst₂ : (σ : Sub Δ Γ) (τ : Sub Θ Δ) → A [ σ ] [ τ ] ≈ A [ σ ∘ τ ]
  cancel : (a : Tm Γ A) (D : Ty Γ j) → D [ wk ] [ single a ] ≈ D
  under : {A D : Ty Γ i} → A ≈ D → (σ : Sub Δ Γ) → A [ σ ] ≈ D [ σ ]
  sub-U : (σ : Sub Δ Γ) → U i [ σ ] ≈ U i
  sub-El : (σ : Sub Δ Γ) (t : Tm Γ (U i)) →
    El t [ σ ] ≈ El (cast (sub-U σ) (t ⟨ σ ⟩))
  lookup : (t : Tm Γ (U i)) → El (cast (sub-U wk) top) [ single t ] ≈ El t
  sub-Empty : (σ : Sub Δ Γ) → Empty [ σ ] ≈ Empty
  sub-Unit : (σ : Sub Δ Γ) → Unit [ σ ] ≈ Unit
  sub-Nat : (σ : Sub Δ Γ) → Nat [ σ ] ≈ Nat
  sub-Π : (σ : Sub Δ Γ) → Π A B [ σ ] ≈ Π (A [ σ ]) (B [ lift σ ])
  sub-Σ : (σ : Sub Δ Γ) → Σ A B [ σ ] ≈ Σ (A [ σ ]) (B [ lift σ ])
  sub-Id : (σ : Sub Δ Γ) {a b : Tm Γ A} → Id a b [ σ ] ≈ Id (a ⟨ σ ⟩) (b ⟨ σ ⟩)
  forget-proof : (D : Ty (Γ ▻ A) j) {a b : Tm Γ A} (p : Tm Γ (Id a b)) →
    D [ wk ] [ at-id p ] ≈ D [ single b ]
  sub-next : (C : Ty (Γ ▻ Nat) j) (n : Tm Γ Nat) (h : Tm Γ (C [ single n ])) →
    C [ next ] [ wk ] [ extend (single n) h ] ≈ C [ single (suc n) ]
  Π-cong : {B D : Ty (Γ ▻ A) j} → B ≈ D → Π A B ≈ Π A D
  Σ-cong : {B D : Ty (Γ ▻ A) j} → B ≈ D → Σ A B ≈ Σ A D
  Id-cong : {a b c d : Tm Γ A} → a ≃ c → b ≃ d → Id a b ≈ Id c d
  El-cong : {a b : Tm Γ (U i)} → a ≃ b → El a ≈ El b
  inst : (B : Ty (Γ ▻ A) j) {x y : Tm Γ A} → x ≃ y → B [ single x ] ≈ B [ single y ]

data _≃_ where
  equal : {t : Tm Γ A} → t ≃ t
  reverse : {s t : Tm Γ A} → s ≃ t → t ≃ s
  then-eq : {s t u : Tm Γ A} → s ≃ t → t ≃ u → s ≃ u
  reindex : {s t : Tm Γ A} → s ≃ t → (σ : Sub Δ Γ) → s ⟨ σ ⟩ ≃ t ⟨ σ ⟩
  lam-cong : {s t : Tm (Γ ▻ A) B} → s ≃ t → lam s ≃ lam t
  app-cong : {f h : Tm Γ (Π A B)} → f ≃ h → (a : Tm Γ A) → app f a ≃ app h a
  β-var : (a : Tm Γ A) → cast (cancel a A) (top ⟨ single a ⟩) ≃ a
  β-app : (b : Tm (Γ ▻ A) B) (a : Tm Γ A) → app (lam b) a ≃ b ⟨ single a ⟩
  β-fst : (a : Tm Γ A) (b : Tm Γ (B [ single a ])) → fst (pair a b) ≃ a
  β-snd : (a : Tm Γ A) (b : Tm Γ (B [ single a ])) →
    snd (pair a b) ≃ cast (rev (inst B (β-fst a b))) b

  β-id : {a : Tm Γ A} (C : Ty (Γ ▻ A ▻ witness a) j) (d : Tm Γ (C [ at-id (refl a) ])) →
    id-induction C d (refl a) ≃ d
  β-unit : (C : Ty (Γ ▻ Unit) j) (d : Tm Γ (C [ single unit ])) →
    unit-induction C d unit ≃ d
  β-zero : (C : Ty (Γ ▻ Nat) j) (z : Tm Γ (C [ single zero ]))
    (s : Tm (Γ ▻ Nat ▻ C) (C [ next ] [ wk ])) → nat-induction C z s zero ≃ z
  β-suc : (C : Ty (Γ ▻ Nat) j) (z : Tm Γ (C [ single zero ]))
    (s : Tm (Γ ▻ Nat ▻ C) (C [ next ] [ wk ])) (n : Tm Γ Nat) →
    let h = nat-induction C z s n in
    nat-induction C z s (suc n) ≃ cast (sub-next C n h) (s ⟨ extend (single n) h ⟩)
