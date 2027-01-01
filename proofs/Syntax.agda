{-# OPTIONS --safe --without-K --two-level #-}

module Syntax where

open import PathRules using (Rules)
import Foundation as F
import Arithmetic.Natural as N
import Arithmetic.Integer as I
import Arithmetic.Euclidean as D
import Arithmetic.Primitive as P
open import Agda.Builtin.String using (String; primStringEquality)
open import Agda.Primitive public using (Level; lzero; lsuc; _⊔_; Setω)
open import Agda.Primitive using (SSetω)

infixl 5 _▻_
infixl 8 _[_] _⟨_⟩
infix 4 _≈_ _≃_

-- Derivations live in the outer, strict universe. There is no
-- operation transporting syntax trees along interval paths. The
-- interpretation of each Spore type still lives in the ordinary
-- universe Set i, including Id, Path and all of their endpoints.
-- Intrinsically typed syntax. The context index bounds the levels of its
-- entries. Sub Δ Γ supplies one term in Δ for each variable of Γ.
-- A finite group of independent assumptions over one prefix. A key
-- identifies a source position, including when several assumptions have
-- exactly the same type. There is no elimination of a fibrant index
-- into the strict syntax of a chain of de Bruijn projections.
record Positions (X : Set) : Set where
  constructor positions
  field
    limit : F.ℕ
    offset : X → F.ℕ
    bounded : ∀ x → offset x N.< limit
    distinct : ∀ {x y} → offset x F.≡ offset y → x F.≡ y

data Ctx : Level → SSetω
data Ty : ∀ {g} → Ctx g → Level → SSetω
data Tm : ∀ {g i} (Γ : Ctx g) → Ty Γ i → SSetω
data Sub : ∀ {d g} → Ctx d → Ctx g → SSetω
data _≈_ : ∀ {g i} {Γ : Ctx g} → Ty Γ i → Ty Γ i → SSetω
data _≃_ : ∀ {g i} {Γ : Ctx g} {A : Ty Γ i} → Tm Γ A → Tm Γ A → SSetω

variable
  g d e i j k : Level
  R : Rules
  X Y : Set
  Γ : Ctx g
  Δ : Ctx d
  Θ : Ctx e
  A : Ty Γ i

data Ctx where
  ε : Ctx lzero
  _▻_ : (Γ : Ctx g) → Ty Γ i → Ctx (g ⊔ i)
  block : (Γ : Ctx g) → Positions X → (X → Ty Γ i) → Ctx (g ⊔ i)

variable
  B : Ty (Γ ▻ A) j
  slots : Positions X
  fields : X → Ty Γ i

data Ty where
  Empty Unit Nat Bool Int Str : Ty Γ lzero
  When : Tm Γ Bool → Ty Γ lzero
  -- Pure logical payload witness (e.g. nonzero divisor evidence).
  -- Runtime ~> functions live strictly outside the pure proof kernel.
  payload : Set → Ty Γ lzero
  -- A logical field may depend on the earlier fields of the
  -- assignment, e.g. the endpoints of a proof used as an element.
  field-type : (X → Set) → Tm Γ (payload X) → Ty Γ lzero
  U : (i : Level) → Ty Γ (lsuc i)
  El : Tm Γ (U i) → Ty Γ i
  List : Ty Γ i → Ty Γ i
  Either : Ty Γ i → Ty Γ j → Ty Γ (i ⊔ j)
  W : (A : Ty Γ i) → Ty (Γ ▻ A) j → Ty Γ (i ⊔ j)
  -- The W induction telescope extends the context by a label, its child
  -- function, then the family of induction hypotheses on those children.
  children : (A : Ty Γ i) → Ty (Γ ▻ A) j → Ty (Γ ▻ A) (i ⊔ j)
  hypotheses : {B : Ty (Γ ▻ A) j} (C : Ty (Γ ▻ W A B) k) → Ty (Γ ▻ A ▻ children A B) (j ⊔ k)
  Π Σ : (A : Ty Γ i) → Ty (Γ ▻ A) j → Ty Γ (i ⊔ j)
  Path : Rules → {A : Ty Γ i} → Tm Γ A → Tm Γ A → Ty Γ i
  paths : Rules → {A : Ty Γ i} → Tm Γ A → Ty (Γ ▻ A) i
  Id : {A : Ty Γ i} → Tm Γ A → Tm Γ A → Ty Γ i
  _[_] : Ty Γ i → Sub Δ Γ → Ty Δ i
  -- In Γ,x:A, the family of witnesses from the fixed endpoint a to x.
  witness : {A : Ty Γ i} → Tm Γ A → Ty (Γ ▻ A) i

data Sub where
  ident : Sub Γ Γ
  wk : Sub (Γ ▻ A) Γ
  drop-block : Sub (block Γ slots fields) Γ
  supply : (σ : Sub Δ Γ) → ((x : X) → Tm Δ (fields x [ σ ])) → Sub Δ (block Γ slots fields)
  _∘_ : Sub Δ Γ → Sub Θ Δ → Sub Θ Γ
  extend : (σ : Sub Δ Γ) → Tm Δ (A [ σ ]) → Sub Δ (Γ ▻ A)
  lift : (σ : Sub Δ Γ) → Sub (Δ ▻ A [ σ ]) (Γ ▻ A)
  single : Tm Γ A → Sub Γ (Γ ▻ A)
  at-path : {a b : Tm Γ A} → Tm Γ (Path R a b) → Sub Γ (Γ ▻ A ▻ paths R a)
  at-id : {a b : Tm Γ A} → Tm Γ (Id a b) → Sub Γ (Γ ▻ A ▻ witness a)
  -- Present two consecutive binders as a single dependent argument.
  at-pair : (A : Ty Γ i) (B : Ty (Γ ▻ A) j) → Sub (Γ ▻ A ▻ B) (Γ ▻ Σ A B)
  unpair : (A : Ty Γ i) (B : Ty (Γ ▻ A) j) → Sub (Γ ▻ Σ A B) (Γ ▻ A ▻ B)
  -- Only independent adjacent binders can be exchanged this way.
  exchange : (A : Ty Γ i) (D : Ty Γ j) → Sub (Γ ▻ A ▻ D [ wk ]) (Γ ▻ D ▻ A [ wk ])
  at-left : (D : Ty Γ j) → Sub (Γ ▻ A) (Γ ▻ Either A D)
  at-right : {D : Ty Γ j} → (A : Ty Γ i) → Sub (Γ ▻ D) (Γ ▻ Either A D)
  at-item : (C : Ty (Γ ▻ List A) j) →
    Sub (Γ ▻ List A ▻ A [ wk ] ▻ C [ wk ]) (Γ ▻ List A)
  item-args : (C : Ty (Γ ▻ List A) j) (x : Tm Γ A) (xs : Tm Γ (List A)) →
    Tm Γ (C [ single xs ]) → Sub Γ (Γ ▻ List A ▻ A [ wk ] ▻ C [ wk ])
  at-sup : (C : Ty (Γ ▻ W A B) k) →
    Sub (Γ ▻ A ▻ children A B ▻ hypotheses C) (Γ ▻ W A B)
  at-child : Sub (Γ ▻ A ▻ children A B ▻ B [ wk ]) (Γ ▻ W A B)
  sup-args : (C : Ty (Γ ▻ W A B) k) →
    Tm (Γ ▻ A ▻ children A B ▻ hypotheses C) (C [ at-sup C ]) →
    (a : Tm Γ A) → Tm Γ (children A B [ single a ]) →
    Sub Γ (Γ ▻ A ▻ children A B ▻ hypotheses C)
  at-sign : (F.ℕ → I.ℤ) → Sub (Γ ▻ Nat) (Γ ▻ Int)
  next : Sub (Γ ▻ Nat) (Γ ▻ Nat)

data Tm where
  top : Tm (Γ ▻ A) (A [ wk ])
  slot : (x : X) → Tm (block Γ slots fields) (fields x [ drop-block ])
  _⟨_⟩ : Tm Γ A → (σ : Sub Δ Γ) → Tm Δ (A [ σ ])
  cast : {A D : Ty Γ i} → A ≈ D → Tm Γ A → Tm Γ D
  literal : X → Tm Γ (payload X)
  field-value : {P : X → Set} → ((a : X) → P a) →
    (v : Tm Γ (payload X)) → Tm Γ (field-type P v)
  code : Ty Γ i → Tm Γ (U i)
  abort : Tm Γ Empty → Tm Γ A
  unit : Tm Γ Unit
  lam : Tm (Γ ▻ A) B → Tm Γ (Π A B)
  app : Tm Γ (Π A B) → (a : Tm Γ A) → Tm Γ (B [ single a ])
  pair : (a : Tm Γ A) → Tm Γ (B [ single a ]) → Tm Γ (Σ A B)
  fst : Tm Γ (Σ A B) → Tm Γ A
  snd : (p : Tm Γ (Σ A B)) → Tm Γ (B [ single (fst p) ])
  apply-top : Tm Γ (Π A B) → Tm (Γ ▻ A) B
  path-refl : (a : Tm Γ A) → Tm Γ (Path R a a)
  path-induction : {a b : Tm Γ A} (C : Ty (Γ ▻ A ▻ paths R a) j) →
    Tm Γ (C [ at-path (path-refl a) ]) → (p : Tm Γ (Path R a b)) → Tm Γ (C [ at-path p ])
  path-induction-refl : {a : Tm Γ A} (C : Ty (Γ ▻ A ▻ paths R a) j)
    (d : Tm Γ (C [ at-path (path-refl a) ])) →
    Tm Γ (Path R (path-induction C d (path-refl a)) d)
  path-transport : {a b : Tm Γ A} (D : Ty (Γ ▻ A) j) → Tm Γ (Path R a b) →
    Tm Γ (D [ single a ]) → Tm Γ (D [ single b ])
  path-transport-refl : {a : Tm Γ A} (D : Ty (Γ ▻ A) j) (v : Tm Γ (D [ single a ])) →
    Tm Γ (Path R (path-transport D (path-refl {R = R} a) v) v)
  id-to-path : {a b : Tm Γ A} → Tm Γ (Id a b) → Tm Γ (Path R a b)
  path-to-id : {a b : Tm Γ A} → Tm Γ (Path R a b) → Tm Γ (Id a b)
  id-round : {a b : Tm Γ A} (p : Tm Γ (Id a b)) →
    Tm Γ (Path R (path-to-id (id-to-path {R = R} p)) p)
  path-round : {a b : Tm Γ A} (p : Tm Γ (Path R a b)) →
    Tm Γ (Path R (id-to-path (path-to-id p)) p)
  function-path : {f h : Tm Γ (Π A B)} →
    Tm (Γ ▻ A) (Path R (apply-top f) (apply-top h)) → Tm Γ (Path R f h)
  refl : (a : Tm Γ A) → Tm Γ (Id a a)
  id-induction : {a b : Tm Γ A} (C : Ty (Γ ▻ A ▻ witness a) j) →
    Tm Γ (C [ at-id (refl a) ]) → (p : Tm Γ (Id a b)) → Tm Γ (C [ at-id p ])
  unit-induction : (C : Ty (Γ ▻ Unit) j) → Tm Γ (C [ single unit ]) →
    (u : Tm Γ Unit) → Tm Γ (C [ single u ])
  zero : Tm Γ Nat
  suc : Tm Γ Nat → Tm Γ Nat

  left : {D : Ty Γ j} → Tm Γ A → Tm Γ (Either A D)
  right : {D : Ty Γ j} → Tm Γ D → Tm Γ (Either A D)
  -- Form the eliminator in the context of its open scrutinee.
  -- This also lets a type-valued elimination serve as a motive.
  either-body : {D : Ty Γ j} (C : Ty (Γ ▻ Either A D) k) →
    Tm (Γ ▻ A) (C [ at-left D ]) → Tm (Γ ▻ D) (C [ at-right A ]) → Tm (Γ ▻ Either A D) C
  nil : Tm Γ (List A)
  item : Tm Γ A → Tm Γ (List A) → Tm Γ (List A)
  list-induction : (C : Ty (Γ ▻ List A) j) → Tm Γ (C [ single nil ]) →
    Tm (Γ ▻ List A ▻ A [ wk ] ▻ C [ wk ]) (C [ at-item C ]) →
    (xs : Tm Γ (List A)) → Tm Γ (C [ single xs ])
  sup : (a : Tm Γ A) → Tm Γ (children A B [ single a ]) → Tm Γ (W A B)
  w-induction : (C : Ty (Γ ▻ W A B) k) →
    Tm (Γ ▻ A ▻ children A B ▻ hypotheses C) (C [ at-sup C ]) →
    (t : Tm Γ (W A B)) → Tm Γ (C [ single t ])
  bit : F.Bool → Tm Γ Bool
  text : String → Tm Γ Str
  same-text : Tm Γ Str → Tm Γ Str → Tm Γ Bool
  bool-body : (C : Ty (Γ ▻ Bool) j) → Tm Γ (C [ single (bit F.false) ]) →
    Tm Γ (C [ single (bit F.true) ]) → Tm (Γ ▻ Bool) C
  digits : F.ℕ → Tm Γ Nat
  integer : I.ℤ → Tm Γ Int
  of-nat neg-succ : Tm Γ Nat → Tm Γ Int
  int-induction : (C : Ty (Γ ▻ Int) j) →
    Tm (Γ ▻ Nat) (C [ at-sign I.pos ]) → Tm (Γ ▻ Nat) (C [ at-sign I.neg ]) →
    (x : Tm Γ Int) → Tm Γ (C [ single x ])
  nat-plus : Tm Γ Nat → Tm Γ Nat → Tm Γ Nat
  difference : Tm Γ Nat → Tm Γ Nat → Tm Γ Int
  nat-le : Tm Γ Nat → Tm Γ Nat → Tm Γ Bool
  add : Tm Γ Int → Tm Γ Int → Tm Γ Int
  le : Tm Γ Int → Tm Γ Int → Tm Γ Bool
  nonzero : Tm Γ Int → Tm Γ Bool
  divmod : P.Part → (x y : Tm Γ Int) → Tm Γ (When (nonzero y)) → Tm Γ Int

  nat-induction : (C : Ty (Γ ▻ Nat) j) → Tm Γ (C [ single zero ]) →
    Tm (Γ ▻ Nat ▻ C) (C [ next ] [ wk ]) → (n : Tm Γ Nat) → Tm Γ (C [ single n ])

either-induction : {D : Ty Γ j} (C : Ty (Γ ▻ Either A D) k) →
  Tm (Γ ▻ A) (C [ at-left D ]) → Tm (Γ ▻ D) (C [ at-right A ]) →
  (x : Tm Γ (Either A D)) → Tm Γ (C [ single x ])
either-induction C l r x = either-body C l r ⟨ single x ⟩

bool-induction : (C : Ty (Γ ▻ Bool) j) → Tm Γ (C [ single (bit F.false) ]) →
  Tm Γ (C [ single (bit F.true) ]) → (b : Tm Γ Bool) → Tm Γ (C [ single b ])
bool-induction C f t b = bool-body C f t ⟨ single b ⟩

data _≈_ where
  same : A ≈ A
  rev : {A D : Ty Γ i} → A ≈ D → D ≈ A
  chain : {A D E : Ty Γ i} → A ≈ D → D ≈ E → A ≈ E
  unfold-paths : (a : Tm Γ A) → paths R a ≈ Path R (a ⟨ wk ⟩) top
  unfold-witness : (a : Tm Γ A) → witness a ≈ Id (a ⟨ wk ⟩) top
  decode : El (code A) ≈ A
  identity : A [ ident ] ≈ A
  subst₂ : (σ : Sub Δ Γ) (τ : Sub Θ Δ) → A [ σ ] [ τ ] ≈ A [ σ ∘ τ ]
  cancel : (a : Tm Γ A) (D : Ty Γ j) → D [ wk ] [ single a ] ≈ D
  under : {A D : Ty Γ i} → A ≈ D → (σ : Sub Δ Γ) → A [ σ ] ≈ D [ σ ]
  -- Supplying the next argument under a simultaneous substitution.
  extend-at : (σ : Sub Δ Γ) (a : Tm Δ (A [ σ ])) →
    B [ lift σ ] [ single a ] ≈ B [ extend σ a ]
  extend-wk : (σ : Sub Δ Γ) (a : Tm Δ (A [ σ ])) (D : Ty Γ j) →
    D [ wk ] [ extend σ a ] ≈ D [ σ ]
  supply-drop : (σ : Sub Δ Γ) (xs : (x : X) → Tm Δ (fields x [ σ ])) (D : Ty Γ j) →
    D [ drop-block {slots = slots} ] [ supply σ xs ] ≈ D [ σ ]
  sub-U : (σ : Sub Δ Γ) → U i [ σ ] ≈ U i
  sub-El : (σ : Sub Δ Γ) (t : Tm Γ (U i)) →
    El t [ σ ] ≈ El (cast (sub-U σ) (t ⟨ σ ⟩))
  lookup-extend : (σ : Sub Δ Γ) (t : Tm Δ (U i)) →
    El (cast (sub-U wk) top) [ extend σ (cast (rev (sub-U σ)) t) ] ≈ El t
  lookup : (t : Tm Γ (U i)) → El (cast (sub-U wk) top) [ single t ] ≈ El t
  sub-Empty : (σ : Sub Δ Γ) → Empty [ σ ] ≈ Empty
  sub-Unit : (σ : Sub Δ Γ) → Unit [ σ ] ≈ Unit
  unit-split : (C : Ty (Γ ▻ Unit) k) → C [ single unit ] [ wk ] ≈ C
  sub-payload : (σ : Sub Δ Γ) → payload X [ σ ] ≈ payload X
  field-list : (P : X → Set) (v : Tm Γ (payload X)) →
    List (field-type P v) ≈ field-type (λ a → F.List (P a)) v
  field-id : {P : X → Set} (f g : (a : X) → P a) (v : Tm Γ (payload X)) →
    Id (field-value f v) (field-value g v) ≈ field-type (λ a → f a F.≡ g a) v
  sub-Either : {D : Ty Γ j} (σ : Sub Δ Γ) → Either A D [ σ ] ≈ Either (A [ σ ]) (D [ σ ])
  sub-pair : (C : Ty (Γ ▻ Σ A B) k) → C [ at-pair A B ] [ unpair A B ] ≈ C
  sub-fields : (D : Ty (Γ ▻ A ▻ B) k) → D [ unpair A B ] [ at-pair A B ] ≈ D
  sub-exchange : {D : Ty Γ j} (C : Ty (Γ ▻ A ▻ D [ wk ]) k) →
    C [ exchange D A ] [ exchange A D ] ≈ C
  sub-components : (C : Ty (Γ ▻ Σ A B) k) (a : Tm Γ A) (b : Tm Γ (B [ single a ])) →
    C [ at-pair A B ] [ extend (single a) b ] ≈ C [ single (pair a b) ]
  sub-left : {D : Ty Γ j} (C : Ty (Γ ▻ Either A D) k) (a : Tm Γ A) →
    (C [ at-left D ]) [ single a ] ≈ C [ single (left a) ]
  sub-right : {D : Ty Γ j} (C : Ty (Γ ▻ Either A D) k) (b : Tm Γ D) →
    (C [ at-right A ]) [ single b ] ≈ C [ single (right b) ]
  sub-List : (σ : Sub Δ Γ) → List A [ σ ] ≈ List (A [ σ ])
  sub-W : (σ : Sub Δ Γ) → W A B [ σ ] ≈ W (A [ σ ]) (B [ lift σ ])
  sub-item : (C : Ty (Γ ▻ List A) j) (x : Tm Γ A) (xs : Tm Γ (List A))
    (ih : Tm Γ (C [ single xs ])) →
    C [ at-item C ] [ item-args C x xs ih ] ≈ C [ single (item x xs) ]
  unfold-children : (a : Tm Γ A) →
    children A B [ single a ] ≈ Π (B [ single a ]) (W A B [ wk ])
  unfold-hypotheses : (C : Ty (Γ ▻ W A B) k) →
    hypotheses C ≈ Π (B [ wk ]) (C [ at-child ])
  sub-sup : (C : Ty (Γ ▻ W A B) k)
    (step : Tm (Γ ▻ A ▻ children A B ▻ hypotheses C) (C [ at-sup C ]))
    (a : Tm Γ A) (f : Tm Γ (children A B [ single a ])) →
    C [ at-sup C ] [ sup-args C step a f ] ≈ C [ single (sup a f) ]
  sub-Bool : (σ : Sub Δ Γ) → Bool [ σ ] ≈ Bool
  sub-Int : (σ : Sub Δ Γ) → Int [ σ ] ≈ Int
  sub-Str : (σ : Sub Δ Γ) → Str [ σ ] ≈ Str
  sub-When : (σ : Sub Δ Γ) (b : Tm Γ Bool) →
    When b [ σ ] ≈ When (cast (sub-Bool σ) (b ⟨ σ ⟩))
  when-literal : (d : I.ℤ) →
    When {Γ = Γ} (nonzero (integer d)) ≈ payload (P.When (D.is-nonzero d))
  when-true : When {Γ = Γ} (bit F.true) ≈ Unit
  when-false : When {Γ = Γ} (bit F.false) ≈ Empty
  when-cong : {x y : Tm Γ Bool} → x ≃ y → When x ≈ When y
  at-pos : (C : Ty (Γ ▻ Int) j) (n : Tm Γ Nat) →
    C [ at-sign I.pos ] [ single n ] ≈ C [ single (of-nat n) ]
  at-neg : (C : Ty (Γ ▻ Int) j) (n : Tm Γ Nat) →
    C [ at-sign I.neg ] [ single n ] ≈ C [ single (neg-succ n) ]
  eta-split : (B : Ty (Γ ▻ A) j) → B [ lift wk ] [ single top ] ≈ B
  sub-Nat : (σ : Sub Δ Γ) → Nat [ σ ] ≈ Nat
  sub-Π : (σ : Sub Δ Γ) → Π A B [ σ ] ≈ Π (A [ σ ]) (B [ lift σ ])
  sub-Σ : (σ : Sub Δ Γ) → Σ A B [ σ ] ≈ Σ (A [ σ ]) (B [ lift σ ])
  sub-Path : (σ : Sub Δ Γ) {a b : Tm Γ A} →
    Path R a b [ σ ] ≈ Path R (a ⟨ σ ⟩) (b ⟨ σ ⟩)
  sub-Id : (σ : Sub Δ Γ) {a b : Tm Γ A} → Id a b [ σ ] ≈ Id (a ⟨ σ ⟩) (b ⟨ σ ⟩)
  forget-proof : (D : Ty (Γ ▻ A) j) {a b : Tm Γ A} (p : Tm Γ (Id a b)) →
    D [ wk ] [ at-id p ] ≈ D [ single b ]
  sub-next : (C : Ty (Γ ▻ Nat) j) (n : Tm Γ Nat) (h : Tm Γ (C [ single n ])) →
    C [ next ] [ wk ] [ extend (single n) h ] ≈ C [ single (suc n) ]
  List-cong : {A D : Ty Γ i} → A ≈ D → List A ≈ List D
  Π-cong : {B D : Ty (Γ ▻ A) j} → B ≈ D → Π A B ≈ Π A D
  Σ-cong : {B D : Ty (Γ ▻ A) j} → B ≈ D → Σ A B ≈ Σ A D
  Path-cong : {a b c d : Tm Γ A} → a ≃ c → b ≃ d → Path R a b ≈ Path R c d
  Id-cast : {D : Ty Γ i} (p : A ≈ D) {a b : Tm Γ A} → Id a b ≈ Id (cast p a) (cast p b)
  Id-cong : {a b c d : Tm Γ A} → a ≃ c → b ≃ d → Id a b ≈ Id c d
  El-cong : {a b : Tm Γ (U i)} → a ≃ b → El a ≈ El b
  -- Congruence for a family of syntax addressed by discrete keys
  -- (for example a variable position with its lookup evidence).
  -- This is meta-level equality, never a Spore proof of Id.
  at-key : (d : (x y : X) → F.Dec (x F.≡ y)) (C : X → Ty Γ i) →
    {x y : X} → x F.≡ y → C x ≈ C y
  inst : (B : Ty (Γ ▻ A) j) {x y : Tm Γ A} → x ≃ y → B [ single x ] ≈ B [ single y ]

data _≃_ where
  equal : {t : Tm Γ A} → t ≃ t
  reverse : {s t : Tm Γ A} → s ≃ t → t ≃ s
  then-eq : {s t u : Tm Γ A} → s ≃ t → t ≃ u → s ≃ u
  reindex : {s t : Tm Γ A} → s ≃ t → (σ : Sub Δ Γ) → s ⟨ σ ⟩ ≃ t ⟨ σ ⟩
  cast-cong : {D : Ty Γ i} (p : A ≈ D) {s t : Tm Γ A} → s ≃ t → cast p s ≃ cast p t
  field-nil : (P : X → Set) (v : Tm Γ (payload X)) →
    cast (field-list P v) nil ≃ field-value (λ _ → F.[]) v
  field-item : (P : X → Set) (f : (a : X) → P a) (fs : (a : X) → F.List (P a))
    (v : Tm Γ (payload X)) →
    cast (field-list P v) (item (field-value f v) (cast (rev (field-list P v)) (field-value fs v))) ≃
      field-value (λ a → f a F.∷ fs a) v
  field-refl : {P : X → Set} (f : (a : X) → P a) (v : Tm Γ (payload X)) →
    cast (field-id f f v) (refl (field-value f v)) ≃ field-value (λ _ → F.refl) v
  code-cong : {D : Ty Γ i} → A ≈ D → code A ≃ code D
  refl-cast : {D : Ty Γ i} (p : A ≈ D) (x : Tm Γ A) →
    cast (rev (Id-cast p)) (refl (cast p x)) ≃ refl x
  refl-cong : {x y : Tm Γ A} (p : x ≃ y) → cast (Id-cong p p) (refl x) ≃ refl y
  at-entry : (d : (x y : X) → F.Dec (x F.≡ y)) {C : X → Ty Γ i}
    (t : (x : X) → Tm Γ (C x)) {x y : X} (e : x F.≡ y) →
    cast (at-key d C e) (t x) ≃ t y
  -- The two derivations may use different proofs of the same
  -- discrete lookup. Their indices have decidable equality. No
  -- corresponding principle is assumed for terms of an Id type.
  same-index : (d : (x y : X) → F.Dec (x F.≡ y)) {x y : X} →
    (t : x F.≡ y → Tm Γ A) (p q : x F.≡ y) → t p ≃ t q
  cast-chain : {D E : Ty Γ i} (p : A ≈ D) (q : D ≈ E) (x : Tm Γ A) →
    cast (chain p q) x ≃ cast q (cast p x)
  cast-back : {D : Ty Γ i} (p : A ≈ D) (x : Tm Γ D) → cast p (cast (rev p) x) ≃ x
  sub-nil : {A : Ty Γ i} (σ : Sub Δ Γ) → cast (sub-List σ) (nil {A = A} ⟨ σ ⟩) ≃ nil
  cast-nil : {D : Ty Γ i} (p : A ≈ D) → cast (List-cong p) nil ≃ nil
  cast-item : {D : Ty Γ i} (p : A ≈ D) (x : Tm Γ A) (xs : Tm Γ (List A)) →
    cast (List-cong p) (item x xs) ≃ item (cast p x) (cast (List-cong p) xs)
  item-cong : {x y : Tm Γ A} {xs ys : Tm Γ (List A)} →
    x ≃ y → xs ≃ ys → item x xs ≃ item y ys
  lam-cong : {s t : Tm (Γ ▻ A) B} → s ≃ t → lam s ≃ lam t
  app-cong : {f h : Tm Γ (Π A B)} → f ≃ h → (a : Tm Γ A) → app f a ≃ app h a
  apply-top-cong : {f h : Tm Γ (Π A B)} → f ≃ h → apply-top f ≃ apply-top h
  -- Changing the argument changes the fibre. Keep the conversion
  -- induced by this very reduction rather than comparing result types.
  argument-cong : (f : Tm Γ (Π A B)) {x y : Tm Γ A} (p : x ≃ y) →
    cast (inst B p) (app f x) ≃ app f y
  sub-lam : (σ : Sub Δ Γ) (b : Tm (Γ ▻ A) B) →
    cast (sub-Π σ) (lam b ⟨ σ ⟩) ≃ lam (b ⟨ lift σ ⟩)
  sub-body : (σ : Sub Δ Γ) (b : Tm (Γ ▻ A) B) (a : Tm Δ (A [ σ ])) →
    cast (extend-at σ a) (b ⟨ lift σ ⟩ ⟨ single a ⟩) ≃ b ⟨ extend σ a ⟩
  sub-top : (σ : Sub Δ Γ) (a : Tm Δ (A [ σ ])) →
    cast (extend-wk σ a A) (top ⟨ extend σ a ⟩) ≃ a
  sub-slot : (σ : Sub Δ Γ) (xs : (x : X) → Tm Δ (fields x [ σ ])) (x : X) →
    cast (supply-drop {slots = slots} σ xs (fields x)) (slot x ⟨ supply σ xs ⟩) ≃ xs x
  sub-wk : (σ : Sub Δ Γ) (a : Tm Δ (A [ σ ])) {D : Ty Γ j} (b : Tm Γ D) →
    cast (extend-wk σ a D) (b ⟨ wk ⟩ ⟨ extend σ a ⟩) ≃ b ⟨ σ ⟩
  β-var : (a : Tm Γ A) → cast (cancel a A) (top ⟨ single a ⟩) ≃ a
  β-app : (b : Tm (Γ ▻ A) B) (a : Tm Γ A) → app (lam b) a ≃ b ⟨ single a ⟩
  β-fst : (a : Tm Γ A) (b : Tm Γ (B [ single a ])) → fst (pair a b) ≃ a
  β-snd : (a : Tm Γ A) (b : Tm Γ (B [ single a ])) →
    snd (pair a b) ≃ cast (rev (inst B (β-fst a b))) b

  η-unit : (x : Tm Γ Unit) → x ≃ unit
  η-pair : (p : Tm Γ (Σ A B)) → pair (fst p) (snd p) ≃ p
  η-function : (f : Tm Γ (Π A B)) →
    lam (cast (eta-split B) (app (cast (sub-Π wk) (f ⟨ wk ⟩)) top)) ≃ f

  β-apply-top : (t : Tm (Γ ▻ A) B) → apply-top (lam t) ≃ t
  β-id-to-path : (a : Tm Γ A) → id-to-path {R = R} (refl a) ≃ path-refl a
  β-id : {a : Tm Γ A} (C : Ty (Γ ▻ A ▻ witness a) j) (d : Tm Γ (C [ at-id (refl a) ])) →
    id-induction C d (refl a) ≃ d
  β-unit : (C : Ty (Γ ▻ Unit) j) (d : Tm Γ (C [ single unit ])) →
    unit-induction C d unit ≃ d
  β-left-open : {D : Ty Γ j} (C : Ty (Γ ▻ Either A D) k)
    (l : Tm (Γ ▻ A) (C [ at-left D ])) (r : Tm (Γ ▻ D) (C [ at-right A ])) →
    either-body C l r ⟨ at-left D ⟩ ≃ l
  β-right-open : {D : Ty Γ j} (C : Ty (Γ ▻ Either A D) k)
    (l : Tm (Γ ▻ A) (C [ at-left D ])) (r : Tm (Γ ▻ D) (C [ at-right A ])) →
    either-body C l r ⟨ at-right A ⟩ ≃ r
  sub-left-term : {D : Ty Γ j} {C : Ty (Γ ▻ Either A D) k}
    (t : Tm (Γ ▻ Either A D) C) (a : Tm Γ A) →
    t ⟨ single (left a) ⟩ ≃ cast (sub-left C a) (t ⟨ at-left D ⟩ ⟨ single a ⟩)
  sub-right-term : {D : Ty Γ j} {C : Ty (Γ ▻ Either A D) k}
    (t : Tm (Γ ▻ Either A D) C) (b : Tm Γ D) →
    t ⟨ single (right b) ⟩ ≃ cast (sub-right C b) (t ⟨ at-right A ⟩ ⟨ single b ⟩)
  β-nil : (C : Ty (Γ ▻ List A) j) (z : Tm Γ (C [ single nil ]))
    (s : Tm (Γ ▻ List A ▻ A [ wk ] ▻ C [ wk ]) (C [ at-item C ])) →
    list-induction C z s nil ≃ z
  β-item : (C : Ty (Γ ▻ List A) j) (z : Tm Γ (C [ single nil ]))
    (s : Tm (Γ ▻ List A ▻ A [ wk ] ▻ C [ wk ]) (C [ at-item C ]))
    (x : Tm Γ A) (xs : Tm Γ (List A)) →
    let ih = list-induction C z s xs in
    list-induction C z s (item x xs) ≃ cast (sub-item C x xs ih) (s ⟨ item-args C x xs ih ⟩)
  β-sup : (C : Ty (Γ ▻ W A B) k)
    (step : Tm (Γ ▻ A ▻ children A B ▻ hypotheses C) (C [ at-sup C ]))
    (a : Tm Γ A) (f : Tm Γ (children A B [ single a ])) →
    w-induction C step (sup a f) ≃ cast (sub-sup C step a f) (step ⟨ sup-args C step a f ⟩)
  β-false : (C : Ty (Γ ▻ Bool) j) (f : Tm Γ (C [ single (bit F.false) ]))
    (t : Tm Γ (C [ single (bit F.true) ])) → bool-induction C f t (bit F.false) ≃ f
  β-true : (C : Ty (Γ ▻ Bool) j) (f : Tm Γ (C [ single (bit F.false) ]))
    (t : Tm Γ (C [ single (bit F.true) ])) → bool-induction C f t (bit F.true) ≃ t
  β-pos : (C : Ty (Γ ▻ Int) j) (p : Tm (Γ ▻ Nat) (C [ at-sign I.pos ]))
    (q : Tm (Γ ▻ Nat) (C [ at-sign I.neg ])) (n : Tm Γ Nat) →
    int-induction C p q (of-nat n) ≃ cast (at-pos C n) (p ⟨ single n ⟩)
  β-neg : (C : Ty (Γ ▻ Int) j) (p : Tm (Γ ▻ Nat) (C [ at-sign I.pos ]))
    (q : Tm (Γ ▻ Nat) (C [ at-sign I.neg ])) (n : Tm Γ Nat) →
    int-induction C p q (neg-succ n) ≃ cast (at-neg C n) (q ⟨ single n ⟩)
  β-plus-zero : (a : Tm Γ Nat) → nat-plus a zero ≃ a
  β-plus-suc : (a b : Tm Γ Nat) → nat-plus a (suc b) ≃ suc (nat-plus a b)
  β-le-zero : (b : Tm Γ Nat) → nat-le zero b ≃ bit F.true
  β-le-suc-zero : (a : Tm Γ Nat) → nat-le (suc a) zero ≃ bit F.false
  β-le-suc : (a b : Tm Γ Nat) → nat-le (suc a) (suc b) ≃ nat-le a b
  β-diff-pos : (a : Tm Γ Nat) → difference a zero ≃ of-nat a
  β-diff-neg : (b : Tm Γ Nat) → difference zero (suc b) ≃ neg-succ b
  β-diff-suc : (a b : Tm Γ Nat) → difference (suc a) (suc b) ≃ difference a b
  β-add-pp : (a b : Tm Γ Nat) → add (of-nat a) (of-nat b) ≃ of-nat (nat-plus a b)
  β-add-pn : (a b : Tm Γ Nat) → add (of-nat a) (neg-succ b) ≃ difference a (suc b)
  β-add-np : (a b : Tm Γ Nat) → add (neg-succ a) (of-nat b) ≃ difference b (suc a)
  β-add-nn : (a b : Tm Γ Nat) →
    add (neg-succ a) (neg-succ b) ≃ neg-succ (suc (nat-plus a b))
  β-le-pp : (a b : Tm Γ Nat) → le (of-nat a) (of-nat b) ≃ nat-le a b
  β-le-np : (a b : Tm Γ Nat) → le (neg-succ a) (of-nat b) ≃ bit F.true
  β-le-pn : (a b : Tm Γ Nat) → le (of-nat a) (neg-succ b) ≃ bit F.false
  β-le-nn : (a b : Tm Γ Nat) → le (neg-succ a) (neg-succ b) ≃ nat-le b a
  β-string : (x y : String) → same-text {Γ = Γ} (text x) (text y) ≃ bit (primStringEquality x y)
  β-digit-zero : digits {Γ = Γ} 0 ≃ zero
  β-digit-next : (n : F.ℕ) → digits {Γ = Γ} (F.suc n) ≃ suc (digits n)
  β-positive : (n : F.ℕ) → integer {Γ = Γ} (I.pos n) ≃ of-nat (digits n)
  β-negative : (n : F.ℕ) → integer {Γ = Γ} (I.neg n) ≃ neg-succ (digits n)
  β-add : (x y : I.ℤ) → add {Γ = Γ} (integer x) (integer y) ≃ integer (x I.+ℤ y)
  β-le : (x y : I.ℤ) → le {Γ = Γ} (integer x) (integer y) ≃ bit (I.le x y)
  β-divmod : (op : P.Part) (x y : I.ℤ) (p : P.When (D.is-nonzero y)) →
    divmod {Γ = Γ} op (integer x) (integer y) (cast (rev (when-literal y)) (literal p))
      ≃ integer (P.compute op x y p)
  β-test : (y : Tm Γ Int) →
    cast (sub-Bool (single y)) (nonzero (cast (sub-Int wk) top) ⟨ single y ⟩) ≃ nonzero y
  β-nonzero : (d : I.ℤ) → nonzero {Γ = Γ} (integer d) ≃ bit (D.is-nonzero d)
  β-zero : (C : Ty (Γ ▻ Nat) j) (z : Tm Γ (C [ single zero ]))
    (s : Tm (Γ ▻ Nat ▻ C) (C [ next ] [ wk ])) → nat-induction C z s zero ≃ z
  β-suc : (C : Ty (Γ ▻ Nat) j) (z : Tm Γ (C [ single zero ]))
    (s : Tm (Γ ▻ Nat ▻ C) (C [ next ] [ wk ])) (n : Tm Γ Nat) →
    let h = nat-induction C z s n in
    nat-induction C z s (suc n) ≃ cast (sub-next C n h) (s ⟨ extend (single n) h ⟩)

β-left : {D : Ty Γ j} (C : Ty (Γ ▻ Either A D) k)
  (l : Tm (Γ ▻ A) (C [ at-left D ])) (r : Tm (Γ ▻ D) (C [ at-right A ])) (a : Tm Γ A) →
  either-induction C l r (left a) ≃ cast (sub-left C a) (l ⟨ single a ⟩)
β-left C l r a = then-eq (sub-left-term (either-body C l r) a)
  (cast-cong (sub-left C a) (reindex (β-left-open C l r) (single a)))

β-right : {D : Ty Γ j} (C : Ty (Γ ▻ Either A D) k)
  (l : Tm (Γ ▻ A) (C [ at-left D ])) (r : Tm (Γ ▻ D) (C [ at-right A ])) (b : Tm Γ D) →
  either-induction C l r (right b) ≃ cast (sub-right C b) (r ⟨ single b ⟩)
β-right C l r b = then-eq (sub-right-term (either-body C l r) b)
  (cast-cong (sub-right C b) (reindex (β-right-open C l r) (single b)))

-- Derive transport by weakening a family over the extra proof variable.
transport-id : {a b : Tm Γ A} (D : Ty (Γ ▻ A) j) → Tm Γ (Id a b) →
  Tm Γ (D [ single a ]) → Tm Γ (D [ single b ])
transport-id {a = a} D p x = cast (forget-proof D p)
  (id-induction (D [ wk ]) (cast (rev (forget-proof D (refl a))) x) p)

-- Function extensionality is a derived term. Its two conversions are
-- explicit and use the same path structure at every argument.
funext : (R : Rules) → {f h : Tm Γ (Π A B)} →
         Tm (Γ ▻ A) (Id (apply-top f) (apply-top h)) → Tm Γ (Id f h)
funext R p = path-to-id (function-path (id-to-path {R = R} p))
