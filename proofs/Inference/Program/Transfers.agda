{-# OPTIONS --safe --without-K #-}

-- Check the complete simultaneous substitution. An operation in the
-- target signature may itself mention previously supplied operations.
-- In particular (move : … → D(i, change(i, x))) must be rechecked
-- against the replacement for change, even if move is a reference.
module Inference.Program.Transfers where

open import Foundation
open import Arithmetic.Natural using (_≤_; _<_; rise; +-zero; +-suc)
open import Evidence.Decision using (Choice; miss; hit; nat?; then-match)
open import Inference.Program.Operands

private
  _>>=_ = then-match

  accept : ∀ {P : Set} → Dec P → Choice P
  accept (yes h) = hit h
  accept (no _) = miss

  variable
    j : ℕ
    fs gs : List Operation
    f g : Operation
    t : Expr
    b : Body
    bs : List Body
    ts : List Expr

arity-of : Signature → ℕ → ℕ
arity-of s j with nat? j (count s)
... | yes _ = result-arity s
... | no _ = j

module Header (s : Signature) where
  private
    n = count s

    Returns : List Operation → Operation → Set
    Returns fs g = (arity g ≤ n) × (family g ≤ n) ×
      (length (indices g) ≡ arity-of s (family g)) × Spine fs (arity g) [] (indices g)

    -- A declaration can refer only to earlier parameters. The result
    -- and the final operation are read from the same written motive.
    data Declarations (fs : List Operation) : List Operation → Set where
      end : Declarations fs []
      add : Returns fs g → Declarations (fs ++ (g ∷ [])) gs → Declarations fs (g ∷ gs)

    declare : ∀ fs gs → Choice (Declarations fs gs)
    declare fs [] = hit end
    declare fs (g ∷ gs) = do
      a ← accept (fits (arity g) n)
      f ← accept (fits (family g) n)
      l ← accept (nat? (length (indices g)) (arity-of s (family g)))
      args ← choice (spine fs (plain (arity g)) retain [] (indices g))
      tail ← declare (fs ++ (g ∷ [])) gs
      hit (add (a , f , l , args) tail)

  private
    terminal = op n n (result s)

  record Formed : Set where
    constructor well-formed
    field
      earlier : Declarations [] (helpers s)
      last : Returns (helpers s) terminal

    motive : Spine (helpers s) n [] (result s)
    motive = snd (snd (snd last))

  formation : Choice Formed
  formation = do
    hs ← declare [] (helpers s)
    add g end ← declare (helpers s) (terminal ∷ [])
    hit (well-formed hs g)

-- Each written family is checked in the domain supplied by the
-- preceding families. Its arguments must inhabit the original prefix.
module Reindex (s : Signature) where
  private
    n = count s

    Allowed : Families → FamilyBody → Set
    Allowed m (named _) = leading m ≡ inherit
    Allowed m (computed _) = ⊤

    allowed : ∀ m b → Choice (Allowed m b)
    allowed m (computed _) = hit tt
    allowed m (named _) with leading m
    ... | inherit = hit refl
    ... | constant = miss

  Row : Families → ℕ → List Expr → Set
  Row m j xs = (length xs ≡ arity-of s j) ×
    SpineAt (operations s) (abstracting n m (arity-of s j)) retain [] xs

  Rows : Families → ℕ → List FamilyBody → Set
  Rows m j [] = ⊤
  Rows m j (b ∷ rest) = Allowed m b × Row m j (arguments b) × Rows m (suc j) rest

  Formed : Families → Set
  Formed retain = ⊤
  Formed m@(redirect _ rows) = (length rows ≡ suc n) × Rows m 0 rows

  private
    -- A malformed row is outside this projection. A properly scoped
    -- expression that fails to inhabit the required prefix is evidence.
    inspect : ∀ m j rows → Choice (Trial (Rows m j rows))
    inspect m j [] = hit (passed tt)
    inspect m j (b ∷ rest) with allowed m b | nat? (length (arguments b)) (arity-of s j)
    ... | miss | _ = miss
    ... | hit _ | no _ = miss
    ... | hit h | yes l with spine (operations s) (abstracting n m (arity-of s j)) retain [] (arguments b)
    ...   | failed _ bad = hit (failed j λ p → bad (snd (fst (snd p))))
    ...   | passed p with inspect m (suc j) rest
    ...     | miss = miss
    ...     | hit (failed k bad) = hit (failed k λ q → bad (snd (snd q)))
    ...     | hit (passed ps) = hit (passed (h , (l , p) , ps))

    nth : ∀ m i j rows → Rows m i rows → j < length rows → Row m (j + i) (row rows j)
    nth m i j [] _ ()
    nth m i zero (_ ∷ _) (_ , p , _) _ = p
    nth m i (suc j) (_ ∷ rows) (_ , _ , ps) (rise l) =
      subst (λ k → Row m k (row rows j)) (+-suc j i) (nth m (suc i) j rows ps l)

  lookup : ∀ {a rows} → Formed (redirect a rows) → ∀ j → j < suc n →
    Row (redirect a rows) j (row rows j)
  lookup {a} {rows} (l , ps) j b = subst (λ k → Row (redirect a rows) k (row rows j)) (+-zero j)
    (nth (redirect a rows) 0 j rows ps (subst (j <_) (sym l) b))

  formation : ∀ m → Choice (Trial (Formed m))
  formation retain = hit (passed tt)
  formation m@(redirect _ rows) with nat? (length rows) (suc n)
  ... | no _ = miss
  ... | yes l with inspect m 0 rows
  ...   | miss = miss
  ...   | hit (failed j bad) = hit (failed j (bad ∘ snd))
  ...   | hit (passed ps) = hit (passed (l , ps))

module Replace (n : ℕ) (fs : List Operation) (bs : List Body) (base : Families) where
  module Target = Eval absent (Symbolic.replace (slot outer) bs)
  frame = λ g → abstracting n base (arity g)
  required : Operation → List Expr
  required g = Symbolic.image base (slot outer) (family g)
    (Target.terms (both (slot parameter) (λ _ → absent)) (indices g))

  -- A named function is checked on the same fresh variables as an
  -- explicit body. Only an abstraction can discard the fresh index.
  applied : Operation → Body → Expr
  applied g (ref j) = use j (variables (arity g))
  applied g (lambda t) = t

  private
    Legal : Body → Set
    Legal (ref _) = leading base ≡ inherit
    Legal (lambda _) = ⊤

    legal : ∀ b → Dec (Legal b)
    legal (lambda _) = yes tt
    legal (ref _) with leading base
    ... | inherit = yes refl
    ... | constant = no λ ()

  Implements : Operation → Body → Set
  Implements g b = Legal b × Derives fs (frame g) (applied g b) (family g) (required g)

  data Aligned : List Operation → List Body → Set where
    end : Aligned [] []
    add : ∀ {ts′} → Implements g b → Aligned gs ts′ → Aligned (g ∷ gs) (b ∷ ts′)

  private
    operation : ∀ g b → Dec (Implements g b)
    operation g b with legal b
    ... | no h = no (h ∘ fst)
    ... | yes ok with check fs (frame g) (applied g b) (family g) (required g)
    ...   | yes p = yes (ok , p)
    ...   | no h = no (h ∘ snd)

    pair : ∀ i gs xs → Trial (Aligned gs xs)
    pair i [] [] = passed end
    pair i [] (_ ∷ _) = failed i λ ()
    pair i (_ ∷ _) [] = failed i λ ()
    pair i (g ∷ gs) (x ∷ xs) with operation g x
    ... | no h = failed i λ { (add p _) → h p }
    ... | yes p with pair (suc i) gs xs
    ...   | failed j h = failed j λ { (add _ q) → h q }
    ...   | passed q = passed (add p q)

  align = λ i → pair i fs bs

  lookup : ∀ {gs xs} → Aligned gs xs → ∀ j → at gs j ≡ hit g → Implements g (get (lambda absent) xs j)
  lookup end _ ()
  lookup (add h _) zero refl = h
  lookup (add _ p) (suc j) e = lookup p j e

module Site (s : Signature) where
  private
    fs′ = operations s
    n = count s

  -- Substitute both the fields and operations and then compute
  -- the indices of the original family at this new result.
  target : Families → List Expr → List Body → List Expr
  target m xs hs = Symbolic.image m (ambient m) n
    (Eval.values absent (Symbolic.replace (ambient m) hs) xs (result s))

  data Checked : Change → Set where
    same-call : Checked preserve
    changed : ∀ {m} → Reindex.Formed s m → length ts ≡ n →
      SpineAt fs′ (plain n) m [] ts → Replace.Aligned n fs′ bs m fs′ bs →
      target m ts bs ≡ result s → Checked (supply m ts bs)

  -- A missing family derivation cannot be reported as a bad field.
  -- Positions count only the explicit suffix, followed by the result.
  private
    explicit : ∀ m ts bs → Reindex.Formed s m → Trial (Checked (supply m ts bs))
    explicit m ts bs ok with nat? (length ts) n
    ... | no h = failed 0 λ { (changed _ l _ _ _) → h l }
    ... | yes l with spine fs′ (plain n) m [] ts
    ...   | failed j h = failed j λ { (changed _ _ p _ _) → h p }
    ...   | passed p with Replace.align n fs′ bs m n
    ...     | failed j h = failed j λ { (changed _ _ _ q _) → h q }
    ...     | passed q with agree (target m ts bs) (result s)
    ...       | no h = failed (width s) λ { (changed _ _ _ _ e) → h e }
    ...       | yes e = passed (changed ok l p q e)

  -- A bad family rules out *all* explicit arguments at this site.
  -- No argument after a failed family has been observed.
  Denied : Change → Position → Set
  Denied c (family-at _) = ¬ Reindex.Formed s (families c)
  Denied c (operand-at _) = ¬ Checked c

  excludes : ∀ {c} i → Denied c i → ¬ Checked c
  excludes (family-at _) bad same-call = bad tt
  excludes (family-at _) bad (changed p _ _ _ _) = bad p
  excludes (operand-at _) bad h = bad h

  data Decision (c : Change) : Set where
    valid : Checked c → Decision c
    denied : ∀ i → Denied c i → Decision c

  decide : ∀ u → Choice (Decision u)
  decide preserve = hit (valid same-call)
  decide (supply m ts bs) with Reindex.formation s m
  ... | miss = miss
  ... | hit (failed j bad) = hit (denied (family-at j) bad)
  ... | hit (passed ok) with explicit m ts bs ok
  ...   | failed j bad = hit (denied (operand-at j) bad)
  ...   | passed p = hit (valid p)
