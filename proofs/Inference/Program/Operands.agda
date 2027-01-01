{-# OPTIONS --safe --without-K #-}

-- Terms in one fibre of a dependent argument telescope. The data
-- machine establishes the leading index. A callback binds its own
-- index and prefix, so its parameter numbers start afresh.
module Inference.Program.Operands where

open import Foundation
open import Arithmetic.Natural using (_<_; _≤_; bottom; rise)
open import Evidence.Decision using (Choice; miss; hit; nat?)

private
  variable
    ℓ : Level
    X : Set ℓ
    j n : ℕ

-- Inside a callback the freshly bound fields and the captured
-- caller fields each form a dependent prefix, with separate origins.
data Origin : Set where
  parameter outer : Origin

both : X → X → Origin → X
both a b parameter = a
both a b outer = b

-- The default makes substitution total on raw terms. It has no
-- typing rule. In particular a short spine cannot produce a field.
data Expr : Set where
  absent : Expr
  slot : Origin → ℕ → Expr
  use : ℕ → List Expr → Expr

pattern arg i = slot parameter i
pattern saved i = slot outer i

-- (i, x₀, …, xₐ₋₁) ↦ Fⱼ(i, ts…). Each argument xₖ has type
-- Fₖ(i, x₀, …, xₖ₋₁). A result may use earlier operations.
record Operation : Set where
  constructor op
  field
    arity family : ℕ
    indices : List Expr
open Operation public

-- B₀ … Bₙ₋₁, C and a list of operations, ending with k.
-- The ordinary fully dependent k is the special case r = n.
record Signature : Set where
  constructor signature
  field
    count result-arity : ℕ
    helpers : List Operation
    result : List Expr

  callback = length helpers
  operations = helpers ++ (op count count result ∷ [])
  width = count + length operations
open Signature public

-- Keep the distinction between a reference and an eta expansion.
-- Only a direct reference can supply a weak size-change link.
data Body : Set where
  ref : ℕ → Body
  lambda : Expr → Body

-- The ordinary call reuses the family. A constant pullback, e.g.
-- [i => F(n)], retains its caller's index even when the next data
-- argument is x. All fields and operations move in that same fibre.
data Pull : Set where
  inherit constant : Pull

project : Pull → X → X → X
project inherit x y = y
project constant x y = x

compose : Pull → Pull → Pull
compose inherit b = b
compose constant _ = constant

through : ∀ (a b : Pull) {x y z : X} → project a x y ≡ x → project b y z ≡ y →
  project (compose a b) x z ≡ x
through inherit b refl q = q
through constant b p q = refl

project-map : ∀ {k} {Y : Set k} (f : X → Y) a x y → f (project a x y) ≡ project a (f x) (f y)
project-map f inherit x y = refl
project-map f constant x y = refl

mapped : ∀ {k} {Y : Set k} (f : X → Y) a {x y} → project a x y ≡ x → project a (f x) (f y) ≡ f x
mapped f a p = trans (sym (project-map f a _ _)) (cong f p)

-- A written family argument can compute the indices of the original
-- family from the new prefix. E.g. (i,a) => D(i,change(i,a)).
data FamilyBody : Set where
  named : ℕ → FamilyBody
  computed : List Expr → FamilyBody

data Families : Set where
  retain : Families
  redirect : Pull → List FamilyBody → Families

leading : Families → Pull
leading retain = inherit
leading (redirect a _) = a

ambient : Families → (ℕ → Expr)
ambient m = project (leading m) (slot parameter) (λ _ → absent)

data Change : Set where
  preserve : Change
  supply : Families → List Expr → List Body → Change

pull : Change → Pull
pull preserve = inherit
pull (supply m _ _) = leading m

families : Change → Families
families preserve = retain
families (supply m _ _) = m

at : List X → ℕ → Choice X
at [] _ = miss
at (x ∷ xs) zero = hit x
at (x ∷ xs) (suc j) = at xs j

get : X → List X → ℕ → X
get d [] _ = d
get d (x ∷ xs) zero = x
get d (x ∷ xs) (suc i) = get d xs i

prefix : ℕ → (ℕ → X) → List X
prefix zero f = []
prefix (suc n) f = f 0 ∷ prefix n (f ∘ suc)

variables : ℕ → List Expr
variables n = prefix n (slot parameter)

arguments : FamilyBody → List Expr
arguments (named n) = variables n
arguments (computed ts) = ts

row : List FamilyBody → ℕ → List Expr
row rows j = arguments (get (computed []) rows j)

Algebra : ∀ {ℓ} → Set ℓ → Set ℓ
Algebra X = ℕ → List X → X

Indices : ∀ {ℓ} → Set ℓ → Set ℓ
Indices X = ℕ → List X → List X

unchanged : Indices X
unchanged _ xs = xs

_∙_ : Indices X → Indices X → Indices X
(h ∙ k) j xs = h j (k j xs)

-- One and the same evaluator instantiates a source type, beta-reduces
-- a newly supplied operation, and interprets an entire invocation.
locals : X → List X → List X → Origin → ℕ → X
locals d xs ys = both (get d xs) (get d ys)

module Eval (d : X) (f : Algebra X) where
  mutual
    term : (Origin → ℕ → X) → Expr → X
    term ρ absent = d
    term ρ (slot a j) = ρ a j
    term ρ (use j xs) = f j (terms ρ xs)

    terms : (Origin → ℕ → X) → List Expr → List X
    terms ρ [] = []
    terms ρ (x ∷ xs) = term ρ x ∷ terms ρ xs

  value : List X → Expr → X
  value xs = term (locals d xs [])

  values : List X → List Expr → List X
  values xs = terms (locals d xs [])

  apply : (ℕ → X) → Body → List X → X
  apply σ (ref j) = f j
  apply σ (lambda t) = λ xs → term (both (get d xs) σ) t

  replace : (ℕ → X) → List Body → Algebra X
  replace σ bs j = apply σ (get (lambda absent) bs j)

  -- The field variables in a family body stand for the supplied
  -- prefix. References to older fields come from the captured frame.
  image : Families → (ℕ → X) → Indices X
  image retain _ = unchanged
  image (redirect _ rows) σ j xs = terms (both (get d xs) σ) (row rows j)

  held : Families → List X → ℕ → X
  held m xs = get d (project (leading m) xs [])

  reindex : Families → List X → Indices X
  reindex m xs = image m (held m xs)

  advance : Change → List X → List X × Algebra X
  advance preserve xs = xs , f
  advance (supply m ts bs) xs = values xs ts , replace (held m xs) bs

module Symbolic = Eval absent use

-- In a fresh binder the family is applied to variables. At the
-- call site it is applied to the actual earlier operands instead.
record Context : Set where
  constructor context
  field
    uses : Families
    fresh-count old-count : ℕ

  limit = both fresh-count old-count

  domain : Origin → ℕ → List Expr
  domain parameter j = Symbolic.image uses (slot outer) j (variables j)
  domain outer j = prefix j (slot outer)
open Context public

plain : ℕ → Context
plain n = context retain n 0

abstracting : ℕ → Families → ℕ → Context
abstracting n m j = context m j (project (leading m) n 0)

standard : ℕ → Signature
standard n = signature n n [] (variables n)

private
  variable
    f : Operation
    fs : List Operation
    Γ : Context
    m : Families
    t : Expr
    ts ps : List Expr

-- Synthesis and spine checking are mutually recursive. Check a
-- later operand against the *actual earlier terms*, not their names
-- in the declaration and not just their family numbers.
mutual
  data Derives (fs : List Operation) (Γ : Context) : Expr → ℕ → List Expr → Set where
    variable′ : ∀ {a} → j < limit Γ a → Derives fs Γ (slot a j) j (domain Γ a j)
    invoke : at fs j ≡ hit f → length ts ≡ arity f → SpineAt fs Γ retain [] ts →
      Derives fs Γ (use j ts) (family f) (Symbolic.values ts (indices f))

  data SpineAt (fs : List Operation) (Γ : Context) (m : Families) : List Expr → List Expr → Set where
    done : SpineAt fs Γ m ps []
    next : Derives fs Γ t (length ps) (Symbolic.image m (ambient m) (length ps) ps) →
      SpineAt fs Γ m (ps ++ (t ∷ [])) ts → SpineAt fs Γ m ps (t ∷ ts)

Has : List Operation → ℕ → Expr → ℕ → List Expr → Set
Has fs n = Derives fs (plain n)

Spine : List Operation → ℕ → List Expr → List Expr → Set
Spine fs n = SpineAt fs (plain n) retain

-- Keep the first rejected operand and its refutation. Rejection is
-- justified by a failed typing premise or unequal normal forms.
data Position : Set where
  family-at operand-at : ℕ → Position

data Trial (P : Set) : Set where
  passed : P → Trial P
  failed : ℕ → ¬ P → Trial P

choice : ∀ {P} → Trial P → Choice P
choice (passed h) = hit h
choice (failed _ _) = miss

fits : ∀ i j → Dec (i ≤ j)
fits zero j = yes bottom
fits (suc i) zero = no λ ()
fits (suc i) (suc j) with fits i j
... | yes p = yes (rise p)
... | no h = no λ { (rise p) → h p }

origin? : ∀ a b → Dec (_≡_ {A = Origin} a b)
origin? parameter parameter = yes refl
origin? parameter outer = no λ ()
origin? outer parameter = no λ ()
origin? outer outer = yes refl

mutual
  same : ∀ x y → Dec (_≡_ {A = Expr} x y)
  same absent absent = yes refl
  same absent (slot _ _) = no λ ()
  same absent (use _ _) = no λ ()
  same (slot _ _) absent = no λ ()
  same (slot a i) (slot b j) with origin? a b | nat? i j
  ... | no h | _ = no λ { refl → h refl }
  ... | _ | no h = no λ { refl → h refl }
  ... | yes refl | yes refl = yes refl
  same (slot _ _) (use _ _) = no λ ()
  same (use _ _) absent = no λ ()
  same (use _ _) (slot _ _) = no λ ()
  same (use i xs) (use j ys) with nat? i j | agree xs ys
  ... | no h | _ = no λ { refl → h refl }
  ... | _ | no h = no λ { refl → h refl }
  ... | yes refl | yes refl = yes refl

  agree : ∀ xs ys → Dec (_≡_ {A = List Expr} xs ys)
  agree [] [] = yes refl
  agree [] (_ ∷ _) = no λ ()
  agree (_ ∷ _) [] = no λ ()
  agree (x ∷ xs) (y ∷ ys) with same x y | agree xs ys
  ... | no h | _ = no λ { refl → h refl }
  ... | _ | no h = no λ { refl → h refl }
  ... | yes refl | yes refl = yes refl

one : ∀ {x y : Operation} → hit x ≡ hit y → x ≡ y
one refl = refl

missing : ∀ {x : Operation} → ¬ (miss ≡ hit x)
missing ()

unique : ∀ {i j qs} → Derives fs Γ t i ps → Derives fs Γ t j qs → (i ≡ j) × (ps ≡ qs)
unique (variable′ _) (variable′ _) = refl , refl
unique (invoke p _ _) (invoke q _ _) with one (trans (sym p) q)
... | refl = refl , refl

mutual
  infer : ∀ fs Γ t → Dec (Σ ℕ λ i → Σ (List Expr) (Derives fs Γ t i))
  infer fs Γ absent = no λ { (_ , _ , ()) }
  infer fs Γ (slot a j) with fits (suc j) (limit Γ a)
  ... | yes p = yes (j , domain Γ a j , variable′ p)
  ... | no h = no λ { (_ , _ , variable′ p) → h p }
  infer fs Γ (use j ts) with at fs j in eq
  ... | miss = no λ { (_ , _ , invoke e _ _) → missing (trans (sym eq) e) }
  ... | hit f with nat? (length ts) (arity f)
  ...   | no h = no λ { (_ , _ , invoke e p _) →
        h (trans p (cong arity (one (trans (sym e) eq)))) }
  ...   | yes p with spine fs Γ retain [] ts
  ...     | failed _ h = no λ { (_ , _ , invoke _ _ q) → h q }
  ...     | passed q = yes (_ , _ , invoke eq p q)

  check : ∀ fs Γ t i ps → Dec (Derives fs Γ t i ps)
  check fs Γ t i ps with infer fs Γ t
  ... | no h = no λ p → h (i , ps , p)
  ... | yes (j , qs , h) with nat? j i
  ...   | no k = no λ p → k (fst (unique h p))
  ...   | yes refl with agree qs ps
  ...     | no k = no λ p → k (snd (unique h p))
  ...     | yes refl = yes h

  spine : ∀ fs Γ m ps ts → Trial (SpineAt fs Γ m ps ts)
  spine fs Γ m ps [] = passed done
  spine fs Γ m ps (x ∷ xs) with check fs Γ x (length ps) (Symbolic.image m (ambient m) (length ps) ps)
  ... | no h = failed (length ps) λ { (next p _) → h p }
  ... | yes p with spine fs Γ m (ps ++ (x ∷ [])) xs
  ...   | failed j h = failed j λ { (next _ q) → h q }
  ...   | passed q = passed (next p q)
