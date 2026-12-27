{-# OPTIONS --safe --without-K --two-level #-}

-- An intrinsically typed observer language. Indices are syntax,
-- including conversions. No constructor asks for a denotation, a
-- relation on closures, or a proof that a program preserves one.
module Cartesian.ObserverSyntax where

open import Foundation hiding (cast)
open import Agda.Primitive using (SSetω)
open import Purity.Lattice using (Purity; pure; runtime; _≤_; _∨_)
open import Task.Tree using (Signature; Command; Reply)

data Equality : Set where
  strict line : Equality

module Language (S : Signature) where
  infixl 5 _▻_
  infixl 8 _[_]
  infix 4 _≈_

  data Ctx : Level → SSetω
  data Ty : ∀ {g} → Ctx g → Level → SSetω
  data Tm : ∀ {g i} (Γ : Ctx g) → Purity → Ty Γ i → SSetω
  data Sub : ∀ {d g} → Ctx d → Ctx g → SSetω
  data _≈_ : ∀ {g i} {Γ : Ctx g} → Ty Γ i → Ty Γ i → SSetω

  variable
    g d i j : Level
    p q t : Purity
    Γ : Ctx g
    Δ : Ctx d
    A : Ty Γ i

  data Ctx where
    ε : Ctx lzero
    _▻_ : (Γ : Ctx g) → Ty Γ i → Ctx (g ⊔ i)

  variable
    B : Ty (Γ ▻ A) j

  data Ty where
    atom : Set → Ty Γ lzero
    U : (i : Level) → Ty Γ (lsuc i)
    El : Tm Γ pure (U i) → Ty Γ i
    Arr : Purity → (A : Ty Γ i) → Ty (Γ ▻ A) j → Ty Γ (i ⊔ j)
    Sum : (A : Ty Γ i) → Ty (Γ ▻ A) j → Ty Γ (i ⊔ j)
    Eq : {A : Ty Γ i} → Equality → Tm Γ pure A → Tm Γ pure A → Ty Γ i
    paths : {A : Ty Γ i} → Equality → Tm Γ pure A → Ty (Γ ▻ A) i
    _[_] : Ty Γ i → Sub Δ Γ → Ty Δ i

  data Sub where
    drop : Sub (Γ ▻ A) Γ
    single : Tm Γ pure A → Sub Γ (Γ ▻ A)
    at-proof : ∀ {k} {a b : Tm Γ pure A} → Tm Γ pure (Eq k a b) →
               Sub Γ (Γ ▻ A ▻ paths k a)
    under : (σ : Sub Δ Γ) → (A : Ty Γ i) → Sub (Δ ▻ (A [ σ ])) (Γ ▻ A)

  maps : Ty Γ i → Ty Γ j → Ty Γ (i ⊔ j)
  maps A B = Arr pure A (B [ drop ])

  Equiv : Ty Γ i → Ty Γ j → Ty Γ (i ⊔ j)

  -- Expose the expanded type as an index in the derivation. The
  -- interpreter recurses on this witness, never on a larger type
  -- expression obtained by expanding the predicate during recursion.
  data Shape (A B : Ty Γ i) : Ty Γ i → SSetω

  data Tm where
    top : Tm (Γ ▻ A) pure (A [ drop ])
    use : Tm Γ p A → (σ : Sub Δ Γ) → Tm Δ p (A [ σ ])
    literal : ∀ {X} → X → Tm Γ pure (atom X)
    map-atom : ∀ {X Y} → (X → Y) → Tm Γ pure (atom X) → Tm Γ pure (atom Y)
    choose : Tm Γ pure (atom Bool) → Tm Γ p A → Tm Γ p A → Tm Γ p A
    code : Ty Γ i → Tm Γ pure (U i)
    lam : Tm (Γ ▻ A) p B → Tm Γ pure (Arr p A B)
    -- Only a pure term can occur as an index.
    app : Tm Γ pure (Arr t A B) → (a : Tm Γ pure A) → Tm Γ t (B [ single a ])
    -- General calls keep the computed index with its dependent result.
    call : Tm Γ p (Arr t A B) → Tm Γ q A → Tm Γ (p ∨ q ∨ t) (Sum A B)
    let-in : {C : Ty Γ j} → Tm Γ p A → Tm (Γ ▻ A) q (C [ drop ]) → Tm Γ (p ∨ q) C
    raise : p ≤ q → Tm Γ p A → Tm Γ q A
    widen : p ≤ q → Tm Γ pure (Arr p A B) → Tm Γ pure (Arr q A B)
    ask : (c : Command S) → Tm Γ runtime (atom (Reply S c))
    diverge : Tm Γ runtime A
    pack : (a : Tm Γ pure A) → Tm Γ pure (B [ single a ]) → Tm Γ pure (Sum A B)
    first : Tm Γ pure (Sum A B) → Tm Γ pure A
    second : (c : Tm Γ pure (Sum A B)) → Tm Γ pure (B [ single (first c) ])
    same : ∀ k (a : Tm Γ pure A) → Tm Γ pure (Eq k a a)
    convert : ∀ {a b : Tm Γ pure A} {k} → Tm Γ pure (Eq k a b) →
              ∀ h → Tm Γ pure (Eq h a b)
    transport : ∀ {k} {a b : Tm Γ pure A} (C : Ty (Γ ▻ A) j) →
                Tm Γ pure (Eq k a b) → Tm Γ pure (C [ single a ]) → Tm Γ pure (C [ single b ])
    -- Only pure arrows have the pointwise equality rules.
    apply-top : Tm Γ pure (Arr pure A B) → Tm (Γ ▻ A) pure B
    funext : {f g : Tm Γ pure (Arr pure A B)} →
             Tm (Γ ▻ A) pure (Eq line (apply-top f) (apply-top g)) → Tm Γ pure (Eq line f g)
    pointwise : {f g : Tm Γ pure (Arr pure A B)} →
                Tm Γ pure (Eq line f g) → Tm (Γ ▻ A) pure (Eq line (apply-top f) (apply-top g))
    id-pointwise : {f g : Tm Γ pure (Arr pure A B)} →
                   Tm Γ pure (Eq strict f g) → Tm (Γ ▻ A) pure (Eq strict (apply-top f) (apply-top g))
    -- The motive can inspect the proof, as well as its endpoint.
    induct : ∀ {k} {a b : Tm Γ pure A} (C : Ty (Γ ▻ A ▻ paths k a) j) →
             Tm Γ pure (C [ at-proof (same k a) ]) →
             (e : Tm Γ pure (Eq k a b)) → Tm Γ pure (C [ at-proof e ])
    weak-compute : ∀ {a : Tm Γ pure A} (C : Ty (Γ ▻ A ▻ paths line a) j) →
                   (d : Tm Γ pure (C [ at-proof (same line a) ])) →
                   Tm Γ pure (Eq line (induct C d (same line a)) d)
    move-refl : ∀ {a : Tm Γ pure A} (C : Ty (Γ ▻ A) j) (d : Tm Γ pure (C [ single a ])) →
                Tm Γ pure (Eq line (transport C (same line a) d) d)
    round : ∀ {k} {a b : Tm Γ pure A} (e : Tm Γ pure (Eq k a b)) h →
            Tm Γ pure (Eq line (convert (convert e h) k) e)
    make-path : {A B C : Ty Γ i} → Shape A B C → Tm Γ pure C → Tm Γ pure (Eq line (code A) (code B))
    make-equiv : {A B C : Ty Γ i} → Shape A B C → Tm Γ pure (Eq line (code A) (code B)) → Tm Γ pure C
    cast : ∀ {A C : Ty Γ i} → A ≈ C → Tm Γ p A → Tm Γ p C

  data _≈_ where
    paths-eq : ∀ {k} {a : Tm Γ pure A} → paths k a ≈ Eq k (use a drop) top
    same-type : A ≈ A
    inverse : {A C : Ty Γ i} → A ≈ C → C ≈ A
    then : {A C D : Ty Γ i} → A ≈ C → C ≈ D → A ≈ D
    decode : El (code A) ≈ A
    atom-sub : ∀ {X} {σ : Sub Δ Γ} → atom X [ σ ] ≈ atom X
    U-sub : ∀ {σ : Sub Δ Γ} → U i [ σ ] ≈ U i
    sub-cong : {A C : Ty Γ i} → A ≈ C → (σ : Sub Δ Γ) → A [ σ ] ≈ C [ σ ]
    cancel : {C : Ty Γ j} (a : Tm Γ pure A) → C [ drop ] [ single a ] ≈ C
    map-sub : {A : Ty Γ i} {B : Ty Γ j} (σ : Sub Δ Γ) →
              maps A B [ σ ] ≈ maps (A [ σ ]) (B [ σ ])
    eq-sub : ∀ {k} {a b : Tm Γ pure A} (σ : Sub Δ Γ) →
             Eq k a b [ σ ] ≈ Eq k (use a σ) (use b σ)
    codes-sub : {A B : Ty Γ i} {k : Equality} (σ : Sub Δ Γ) →
                Eq k (code A) (code B) [ σ ] ≈ Eq k (code (A [ σ ])) (code (B [ σ ]))
    decode-at : (A : Ty Γ i) → El (cast U-sub top) [ single (code A) ] ≈ A
    arr-sub : (σ : Sub Δ Γ) → Arr p A B [ σ ] ≈ Arr p (A [ σ ]) (B [ under σ A ])
    sum-sub : (σ : Sub Δ Γ) → Sum A B [ σ ] ≈ Sum (A [ σ ]) (B [ under σ A ])

  id-funext : {f g : Tm Γ pure (Arr pure A B)} →
              Tm (Γ ▻ A) pure (Eq strict (apply-top f) (apply-top g)) → Tm Γ pure (Eq strict f g)
  id-funext p = convert (funext (convert p line)) strict

  apply-map : {A : Ty Γ i} {B : Ty Γ j} → Tm Γ pure (maps A B) → Tm Γ pure A → Tm Γ pure B
  apply-map f a = cast (cancel a) (app f a)

  change-map : {A : Ty Γ i} {B : Ty Γ j} → Tm Γ pure (maps A B) →
               (σ : Sub Δ Γ) → Tm Δ pure (maps (A [ σ ]) (B [ σ ]))
  change-map f σ = cast (map-sub σ) (use f σ)

  contractible : Ty Γ i → Ty Γ i
  contractible A = Sum A (Arr pure (A [ drop ]) (Eq line (use top drop) top))
  fibre : {A : Ty Γ i} {B : Ty Γ j} → Tm Γ pure (maps A B) → Tm Γ pure B → Ty Γ (i ⊔ j)
  fibre {A = A} f y = Sum A (Eq line (apply-map (change-map f drop) top) (use y drop))
  is-equiv : {A : Ty Γ i} {B : Ty Γ j} → Tm Γ pure (maps A B) → Ty Γ (i ⊔ j)
  is-equiv {B = B} f = Arr pure B (contractible (fibre (change-map f drop) top))

  -- Equivalence is expanded in the language itself. In particular,
  -- a pair of functions is not sufficient evidence.
  Equiv A B = Sum (maps A B) (is-equiv (cast (map-sub drop) top))

  data Shape A B where
    expanded : Shape A B (Equiv A B)

  to-path : {A B : Ty Γ i} → Tm Γ pure (Equiv A B) → Tm Γ pure (Eq line (code A) (code B))
  to-path = make-path expanded
  to-equiv : {A B : Ty Γ i} → Tm Γ pure (Eq line (code A) (code B)) → Tm Γ pure (Equiv A B)
  to-equiv = make-equiv expanded

  coe : {A B : Ty Γ i} → Tm Γ pure (Eq line (code A) (code B)) → Tm Γ pure A → Tm Γ pure B
  coe {A = A} {B} e a = cast (decode-at B)
    (transport (El (cast U-sub top)) e (cast (inverse (decode-at A)) a))
