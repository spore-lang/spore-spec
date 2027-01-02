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

-- Function parameters need not have distinct families. Each
-- declaration identifies its family and uses the initial segment
-- required by that family. The sequential order remains the default.
data Domains : Set where
  sequential : Domains
  listed : List ℕ → Domains

record Operation : Set where
  constructor declared-op
  field
    profile : Domains
    arity family : ℕ
    indices : List Expr
open Operation public

pattern op n j ps = declared-op sequential n j ps

-- B₀ … Bₙ₋₁, C and optionally more families D(i, …, y : C(…)),
-- E(i, …, y, z : D(…, y)), … . Only B₀ … Bₙ₋₁ are fields
-- of the recursive function. The last operation is still k.
record Signature : Set where
  constructor telescope
  field
    count result-arity extra : ℕ
    helpers : List Operation
    result : List Expr

  last-family = count + extra
  callback = length helpers
  operations = helpers ++ (op count count result ∷ [])
  width = count + length operations
open Signature public

pattern signature n r hs ps = telescope n r zero hs ps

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

-- On the return path the fresh fields are the caller's. Saved slot
-- zero holds the child result, followed by the local let bindings.
data Placement : Set where
  let-bound inserted : Placement

data Continuation : Set where
  forward : Continuation
  continue : Placement → List Expr → Expr → Continuation

pattern resume us t = continue let-bound us t
pattern inline us t = continue inserted us t

-- An inline call occurs exactly once in the first expression. Its
-- result is not a named binder in any subsequent expression.
mutual
  holes : Expr → ℕ
  holes (saved zero) = 1
  holes (use _ ts) = occurrences ts
  holes _ = 0

  occurrences : List Expr → ℕ
  occurrences [] = 0
  occurrences (t ∷ ts) = holes t + occurrences ts

data Change : Set where
  preserve : Change
  provide : Families → List Expr → List Body → Continuation → Change

pattern supply m ts bs = provide m ts bs forward

pending : Change → Continuation
pending preserve = forward
pending (provide _ _ _ k) = k

pull : Change → Pull
pull preserve = inherit
pull (provide m _ _ _) = leading m

families : Change → Families
families preserve = retain
families (provide m _ _ _) = m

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

Fibre : ∀ {ℓ} → Set ℓ → Set ℓ
Fibre X = List X × Algebra X × Indices X

unchanged : Indices X
unchanged _ xs = xs

_∙_ : Indices X → Indices X → Indices X
(h ∙ k) j xs = h j (k j xs)

-- One and the same evaluator instantiates a source type, beta-reduces
-- a newly supplied operation, and interprets an entire invocation.
locals : X → List X → List X → Origin → ℕ → X
locals d xs ys = both (get d xs) (get d ys)

arity-of : Signature → ℕ → ℕ
arity-of s j with nat? j (count s)
... | yes _ = result-arity s
... | no _ = j

-- A value of C may depend on fewer fields than a later D that
-- quantifies over it. Read exactly C's declared prefix at its slot.
take : ℕ → List X → List X
take zero _ = []
take (suc _) [] = []
take (suc i) (x ∷ xs) = x ∷ take i xs

inputs : Signature → ℕ → List X → List X
inputs s j = take (arity-of s j)

module Eval (d : X) (f : Algebra X) where
  mutual
    term : (Origin → ℕ → X) → Expr → X
    term ρ absent = d
    term ρ (slot a j) = ρ a j
    term ρ (use j xs) = f j (terms ρ xs)

    terms : (Origin → ℕ → X) → List Expr → List X
    terms ρ [] = []
    terms ρ (x ∷ xs) = term ρ x ∷ terms ρ xs

  private
    restrict : ∀ ρ i ts → terms ρ (take i ts) ≡ take i (terms ρ ts)
    restrict ρ zero ts = refl
    restrict ρ (suc i) [] = refl
    restrict ρ (suc i) (t ∷ ts) = cong (term ρ t ∷_) (restrict ρ i ts)

  domains : ∀ ρ s j ps → terms ρ (inputs s j ps) ≡ inputs s j (terms ρ ps)
  domains ρ s j = restrict ρ (arity-of s j)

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
  advance (provide m ts bs _) xs = values xs ts , replace (held m xs) bs

  -- Execute each binding once, in the caller's environment.
  run : List X → List X → List Expr → Expr → X
  run xs ys [] t = term (locals d xs ys) t
  run xs ys (u ∷ us) t = run xs (ys ++ (term (locals d xs ys) u ∷ [])) us t

  unwind : Continuation → List X → X → X
  unwind forward xs y = y
  unwind (continue _ us t) xs y = run xs (y ∷ []) us t

goal : X → Signature → Fibre X → List X
goal d s (xs , f , α) = α (count s) (Eval.values d f xs (result s))

shift : X → Fibre X → Change → Fibre X
shift d (xs , f , α) c =
  let ys , g = Eval.advance d f c xs
  in ys , g , (α ∙ Eval.reindex d f (families c) xs)

module Symbolic = Eval absent use

-- Expand local definitions for conversion, leaving the child result
-- neutral. Caller types do not acquire a reference to that result.
expand : List Expr → Expr → Expr
expand bs = Symbolic.term (both (slot parameter) (get absent bs))

weaken : List Expr → List Expr
weaken = Symbolic.terms (both (slot parameter) (λ _ → absent))

requested : Domains → ℕ → ℕ
requested sequential j = j
requested (listed is) j = get 0 is j

-- A bound match can return any declared family. Its index terms may
-- mention older values in the same telescope.
SlotType = ℕ × List Expr

lookup-slot : List SlotType → ℕ → SlotType
lookup-slot = get (0 , [])

data Context : Set where
  parameterized : Domains → Families → ℕ → ℕ → Context
  received : ℕ → List SlotType → Context

pattern context m n k = parameterized sequential m n k
waiting : ℕ → List Expr → Context
waiting n ps = received n ((n , weaken ps) ∷ [])

limit : Context → Origin → ℕ
limit (parameterized _ _ n k) = both n k
limit (received n ds) = both n (length ds)

number : Context → Origin → ℕ → ℕ
number (received _ ds) outer j = fst (lookup-slot ds j)
number (received _ _) parameter j = j
number (parameterized d _ _ _) parameter j = requested d j
number (parameterized _ _ _ _) outer j = j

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

-- Keep the first rejected operand and its refutation. Rejection is
-- justified by a failed typing premise or unequal normal forms.
data Position : Set where
  family-at operand-at : ℕ → Position
  post-at : ℕ → List ℕ → Position

data Verdict (E P : Set) : Set where
  passed : P → Verdict E P
  failed : E → ¬ P → Verdict E P

Trial = Verdict ℕ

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

module Typing (s : Signature) where
  domain : Context → Origin → ℕ → List Expr
  domain (parameterized d m _ _) parameter j =
    let i = requested d j in Symbolic.image m (slot outer) i (inputs s i (variables j))
  domain (parameterized _ _ _ _) outer j = inputs s j (prefix j (slot outer))
  domain (received _ _) parameter j = inputs s j (variables j)
  domain (received _ ds) outer j = snd (lookup-slot ds j)

  -- Synthesis and spine checking are mutually recursive. Check a
  -- later operand against the *actual earlier terms*, not their names
  -- in the declaration and not just their family numbers.
  mutual
    data Derives (fs : List Operation) (Γ : Context) : Expr → ℕ → List Expr → Set where
      variable′ : ∀ {a} → j < limit Γ a → Derives fs Γ (slot a j) (number Γ a j) (domain Γ a j)
      invoke : at fs j ≡ hit f → length ts ≡ arity f → Arguments fs Γ (profile f) retain [] ts →
        Derives fs Γ (use j ts) (family f) (Symbolic.values ts (indices f))

    data Arguments (fs : List Operation) (Γ : Context) (d : Domains) (m : Families) : List Expr → List Expr → Set where
      done : Arguments fs Γ d m ps []
      next : Derives fs Γ t (requested d (length ps))
        (Symbolic.image m (ambient m) (requested d (length ps)) (inputs s (requested d (length ps)) ps)) →
        Arguments fs Γ d m (ps ++ (t ∷ [])) ts → Arguments fs Γ d m ps (t ∷ ts)

  SpineAt : List Operation → Context → Families → List Expr → List Expr → Set
  SpineAt fs Γ = Arguments fs Γ sequential

  Has : List Operation → ℕ → Expr → ℕ → List Expr → Set
  Has fs n = Derives fs (plain n)

  Spine : List Operation → ℕ → List Expr → List Expr → Set
  Spine fs n = SpineAt fs (plain n) retain

  unique : ∀ {i j qs} → Derives fs Γ t i ps → Derives fs Γ t j qs → (i ≡ j) × (ps ≡ qs)
  unique (variable′ _) (variable′ _) = refl , refl
  unique (invoke p _ _) (invoke q _ _) with one (trans (sym p) q)
  ... | refl = refl , refl

  mutual
    infer : ∀ fs Γ t → Dec (Σ ℕ λ i → Σ (List Expr) (Derives fs Γ t i))
    infer fs Γ absent = no λ { (_ , _ , ()) }
    infer fs Γ (slot a j) with fits (suc j) (limit Γ a)
    ... | yes p = yes (number Γ a j , domain Γ a j , variable′ p)
    ... | no h = no λ { (_ , _ , variable′ p) → h p }
    infer fs Γ (use j ts) with at fs j in eq
    ... | miss = no λ { (_ , _ , invoke e _ _) → missing (trans (sym eq) e) }
    ... | hit f with nat? (length ts) (arity f)
    ...   | no h = no λ { (_ , _ , invoke e p _) →
          h (trans p (cong arity (one (trans (sym e) eq)))) }
    ...   | yes p with supply-args fs Γ (profile f) retain [] ts
    ...     | failed _ h = no λ { (_ , _ , invoke e _ q) → h (subst (λ g → Arguments fs Γ (profile g) retain [] ts) (one (trans (sym e) eq)) q) }
    ...     | passed q = yes (_ , _ , invoke eq p q)

    check : ∀ fs Γ t i ps → Dec (Derives fs Γ t i ps)
    check fs Γ t i ps with infer fs Γ t
    ... | no h = no λ p → h (i , ps , p)
    ... | yes (j , qs , h) with nat? j i
    ...   | no k = no λ p → k (fst (unique h p))
    ...   | yes refl with agree qs ps
    ...     | no k = no λ p → k (snd (unique h p))
    ...     | yes refl = yes h

    supply-args : ∀ fs Γ d m ps ts → Trial (Arguments fs Γ d m ps ts)
    supply-args fs Γ d m ps [] = passed done
    supply-args fs Γ d m ps (x ∷ xs) with check fs Γ x (requested d (length ps))
      (Symbolic.image m (ambient m) (requested d (length ps)) (inputs s (requested d (length ps)) ps))
    ... | no h = failed (length ps) λ { (next p _) → h p }
    ... | yes p with supply-args fs Γ d m (ps ++ (x ∷ [])) xs
    ...   | failed j h = failed j λ { (next _ q) → h q }
    ...   | passed q = passed (next p q)

  spine : ∀ fs Γ m ps ts → Trial (SpineAt fs Γ m ps ts)
  spine fs Γ = supply-args fs Γ sequential
