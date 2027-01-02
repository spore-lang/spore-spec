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

module Header (s : Signature) where
  open Typing s
  private
    n = count s

    -- Each repeated parameter has a real, earlier, well-typed
    -- dependency prefix. Comparing only the family numbers would
    -- silently admit a callback before the field it depends on.
    Slots : List Operation → Domains → ℕ → List ℕ → Set
    Slots fs d i [] = ⊤
    Slots fs d i (j ∷ js) = (j ≤ last-family s) × (arity-of s j ≤ i) ×
      SpineAt fs (parameterized d retain i 0) retain [] (inputs s j (variables i)) × Slots fs d (suc i) js

    slots : ∀ fs d i js → Choice (Slots fs d i js)
    slots fs d i [] = hit tt
    slots fs d i (j ∷ js) = do
      ok ← accept (fits j (last-family s))
      bound ← accept (fits (arity-of s j) i)
      typed ← choice (spine fs (parameterized d retain i 0) retain [] (inputs s j (variables i)))
      rest ← slots fs d (suc i) js
      hit (ok , bound , typed , rest)

    DomainsOK : List Operation → Domains → ℕ → Set
    DomainsOK fs sequential k = k ≤ suc (last-family s)
    DomainsOK fs (listed js) k = (length js ≡ k) × Slots fs (listed js) 0 js

    domains-ok : ∀ fs d k → Choice (DomainsOK fs d k)
    domains-ok fs sequential k = accept (fits k (suc (last-family s)))
    domains-ok fs (listed js) k = do
      exact ← accept (nat? (length js) k)
      ok ← slots fs (listed js) 0 js
      hit (exact , ok)

    Returns : List Operation → Operation → Set
    Returns fs g = DomainsOK fs (profile g) (arity g) × (family g ≤ last-family s) ×
      (length (indices g) ≡ arity-of s (family g)) ×
      SpineAt fs (parameterized (profile g) retain (arity g) 0) retain [] (indices g)

    -- A declaration can refer only to earlier parameters. The result
    -- and the final operation are read from the same written motive.
    data Declarations (fs : List Operation) : List Operation → Set where
      end : Declarations fs []
      add : Returns fs g → Declarations (fs ++ (g ∷ [])) gs → Declarations fs (g ∷ gs)

    declare : ∀ fs gs → Choice (Declarations fs gs)
    declare fs [] = hit end
    declare fs (g ∷ gs) = do
      a ← domains-ok fs (profile g) (arity g)
      f ← accept (fits (family g) (last-family s))
      l ← accept (nat? (length (indices g)) (arity-of s (family g)))
      args ← choice (spine fs (parameterized (profile g) retain (arity g) 0) retain [] (indices g))
      tail ← declare (fs ++ (g ∷ [])) gs
      hit (add (a , f , l , args) tail)

  private
    terminal = op n n (result s)

  record Formed : Set where
    constructor well-formed
    field
      prefix-ok : result-arity s ≤ n
      earlier : Declarations [] (helpers s)
      last : Returns (helpers s) terminal

    motive : Spine (helpers s) n [] (result s)
    motive = snd (snd (snd last))

  formation : Choice Formed
  formation = do
    l ← accept (fits (result-arity s) n)
    hs ← declare [] (helpers s)
    add g end ← declare (helpers s) (terminal ∷ [])
    hit (well-formed l hs g)

-- Each written family is checked in the domain supplied by the
-- preceding families. Its arguments must inhabit the original prefix.
module Reindex (s : Signature) where
  open Typing s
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
  Formed m@(redirect _ rows) = (length rows ≡ suc (last-family s)) × Rows m 0 rows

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

  lookup : ∀ {a rows} → Formed (redirect a rows) → ∀ j → j < suc (last-family s) →
    Row (redirect a rows) j (row rows j)
  lookup {a} {rows} (l , ps) j b = subst (λ k → Row (redirect a rows) k (row rows j)) (+-zero j)
    (nth (redirect a rows) 0 j rows ps (subst (j <_) (sym l) b))

  formation : ∀ m → Choice (Trial (Formed m))
  formation retain = hit (passed tt)
  formation m@(redirect _ rows) with nat? (length rows) (suc (last-family s))
  ... | no _ = miss
  ... | yes l with inspect m 0 rows
  ...   | miss = miss
  ...   | hit (failed j bad) = hit (failed j (bad ∘ snd))
  ...   | hit (passed ps) = hit (passed (l , ps))

module Replace (s : Signature) (fs : List Operation) (bs : List Body) (base : Families) where
  open Typing s
  private n = count s
  module Target = Eval absent (Symbolic.replace (slot outer) bs)
  frame = λ g → parameterized (profile g) base (arity g) (project (leading base) n 0)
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

-- The same call rule checks both the descent and the return path.
Log = List (ℕ × List Expr)

-- Visit every application in the same order as inference. A
-- reference to a let is one visit, even when it expands to a call.
module Read (s : Signature) (Γ : Context) (zs : List Expr) where
  open Typing s
  private fs′ = operations s
  mutual
    term : ∀ t {j qs} → Derives fs′ Γ (expand zs t) j qs → Log
    term (use _ ts) {j} {qs} (invoke _ _ h) = args ts h ++ ((j , qs) ∷ [])
    term (slot _ _) {j} {qs} h = (j , qs) ∷ []

    args : ∀ ts {d qs} → Arguments fs′ Γ d retain qs
      (Symbolic.terms (both (slot parameter) (get absent zs)) ts) → Log
    args [] done = []
    args (t ∷ ts) (next h p) = term t h ++ args ts p

  -- On a failed conversion the checker has synthesized the
  -- offender, but no enclosing call beyond it. Replay the same
  -- left-to-right prefix, including the last inferred type.
  mutual
    mismatch : Expr → List ℕ × Log
    mismatch t with infer fs′ Γ (expand zs t)
    ... | yes (_ , _ , h) = [] , term t h
    ... | no _ = descend t

    descend : Expr → List ℕ × Log
    descend (use i ts) with at fs′ i
    ... | hit f = within (profile f) [] ts
    ... | miss = [] , []
    descend _ = [] , []

    within : Domains → List Expr → List Expr → List ℕ × Log
    within d qs [] = [] , []
    within d qs (x ∷ xs) with check fs′ Γ (expand zs x) (requested d (length qs)) (inputs s (requested d (length qs)) qs)
    ... | no _ = let path , log = mismatch x in (length qs ∷ path) , log
    ... | yes h = let path , log = within d (qs ++ (expand zs x ∷ [])) xs
                  in path , term x h ++ log

module Post (s : Signature) (ps : List Expr) where
  open Typing s
  private
    fs′ = operations s
    n = count s
    Γ = waiting n ps

  -- Include unused RHSs. Checking only the fully inlined answer
  -- would erase a bad let when the final expression ignores it.
  data Sequence (zs : List Expr) : List Expr → Expr → Set where
    yield : Derives fs′ Γ (expand zs t) n (weaken (result s)) → Sequence zs [] t
    bind : ∀ {u i qs} → Derives fs′ Γ (expand zs u) i qs →
      Sequence (zs ++ (expand zs u ∷ [])) ts t → Sequence zs (u ∷ ts) t

  private
    Placed : Placement → List Expr → Expr → Set
    Placed let-bound _ _ = ⊤
    Placed inserted [] t = holes t ≡ 1
    Placed inserted (u ∷ us) t = (holes u ≡ 1) × (occurrences (t ∷ us) ≡ 0)

    placed : ∀ b us t → Choice (Placed b us t)
    placed let-bound _ _ = hit tt
    placed inserted [] t = accept (nat? (holes t) 1)
    placed inserted (u ∷ us) t = do
      one′ ← accept (nat? (holes u) 1)
      rest ← accept (nat? (occurrences (t ∷ us)) 0)
      hit (one′ , rest)

  Completes : Continuation → Set
  Completes forward = ps ≡ result s
  Completes (continue b us t) = Placed b us t × Sequence (saved 0 ∷ []) us t

  -- Read the inferred let types from exactly the derivation used
  -- by preservation. Slot zero in an index stays neutral.
  private
    module Here = Read s Γ

    trace : ∀ {zs us t} → Sequence zs us t → Log
    trace {zs} {t = t} (yield h) = Here.term zs t h
    trace {zs} (bind {u = u} h q) = Here.term zs u h ++ trace q

  private
    decide : ∀ j zs us t → Verdict (ℕ × List ℕ × Log) (Sequence zs us t)
    decide j zs [] t with check fs′ Γ (expand zs t) n (weaken (result s))
    ... | yes h = passed (yield h)
    ... | no bad = failed (j , Here.mismatch zs t) λ { (yield h) → bad h }
    decide j zs (u ∷ us) t with infer fs′ Γ (expand zs u)
    ... | no bad = failed (j , Here.mismatch zs u) λ { (bind h _) → bad (_ , _ , h) }
    ... | yes (_ , _ , h) with decide (suc j) (zs ++ (expand zs u ∷ [])) us t
    ...   | failed (i , path , log) bad =
            failed (i , path , Here.term zs u h ++ log) λ { (bind _ q) → bad q }
    ...   | passed q = passed (bind h q)

  inspect : ∀ b us t → Choice (Verdict (ℕ × List ℕ × Log) (Completes (continue b us t)))
  inspect b us t with placed b us t
  ... | miss = miss
  ... | hit h with decide 0 (saved 0 ∷ []) us t
  ...   | failed i bad = hit (failed i (bad ∘ snd))
  ...   | passed q = hit (passed (h , q))

  -- The inserted child's own visit is already in the expression.
  record-child : Placement → Log → Log
  record-child let-bound log = (n , ps) ∷ log
  record-child inserted log = log

  entries : ∀ {k} → Completes k → Log
  entries {forward} _ = (n , ps) ∷ []
  entries {continue b _ _} (_ , h) = record-child b (trace h)

module Site (s : Signature) where
  open Typing s
  private
    fs′ = operations s
    n = count s

  -- Substitute both the fields and operations and then compute
  -- the indices of the original family at this new result.
  target : Families → List Expr → List Body → List Expr
  target m xs hs = Symbolic.image m (ambient m) n
    (Eval.values absent (Symbolic.replace (ambient m) hs) xs (result s))

  child : Change → List Expr
  child preserve = result s
  child (provide m ts bs _) = target m ts bs

  -- A callee has its own target even when the caller does not
  -- forward it. Separate the input rule from the use of its result.
  data Supplied : Change → Set where
    kept : Supplied preserve
    supplied : ∀ {m k} → Reindex.Formed s m → length ts ≡ n →
      SpineAt fs′ (plain n) m [] ts → Replace.Aligned s fs′ bs m fs′ bs →
      Supplied (provide m ts bs k)

  Checked : Change → Set
  Checked c = Supplied c × Post.Completes s (child c) (pending c)

  returns : ∀ {c} → Checked c → Log
  returns {c} (_ , h) = Post.entries s (child c) {pending c} h

  private
    entries : Families → List Expr → List Expr → Log
    entries m ps [] = []
    entries m ps (x ∷ xs) =
      (length ps , Symbolic.image m (ambient m) (length ps) (inputs s (length ps) ps)) ∷ entries m (ps ++ (x ∷ [])) xs

  fields : Change → Log
  fields preserve = entries retain [] (variables n)
  fields (provide m xs _ _) = entries m [] xs

  -- For an interrupted spine the last synthesized type may differ
  -- from the expected domain. Read it before stopping, and keep
  -- every field if the first failure was in a later callback.
  private
    inferred : ℕ → List Expr → Log
    inferred _ [] = []
    inferred k (t ∷ ts) with infer fs′ (plain n) t
    ... | no _ = []
    ... | yes (i , ps , _) with k
    ...   | zero = (i , ps) ∷ []
    ...   | suc j = (i , ps) ∷ inferred j ts

  attempted : Change → ℕ → Log
  attempted preserve j = inferred j (variables n)
  attempted (provide _ xs _ _) j = inferred j xs

  -- A bad family rules out *all* explicit arguments at this site.
  -- No argument after a failed family has been observed.
  Denied : Change → Position → Set
  Denied c (family-at _) = ¬ Reindex.Formed s (families c)
  Denied c (operand-at _) = ¬ Checked c
  Denied c (post-at _ _) = (¬ Checked c) × Log

  family-ok : ∀ {c} → Supplied c → Reindex.Formed s (families c)
  family-ok kept = tt
  family-ok (supplied h _ _ _) = h

  excludes : ∀ {c} i → Denied c i → ¬ Checked c
  excludes (family-at _) bad h = bad (family-ok (fst h))
  excludes (operand-at _) bad h = bad h
  excludes (post-at _ _) (bad , _) h = bad h

  data Decision (c : Change) : Set where
    valid : Checked c → Decision c
    denied : ∀ i → Denied c i → Decision c

  data Inputs (c : Change) : Set where
    ready : Supplied c → Inputs c
    implicit : ∀ (j : ℕ) → ¬ Reindex.Formed s (families c) → Inputs c
    argument : ∀ (j : ℕ) → ¬ Supplied c → Inputs c

  prepare : ∀ c → Choice (Inputs c)
  prepare preserve = hit (ready kept)
  prepare (provide m ts bs k) with Reindex.formation s m
  ... | miss = miss
  ... | hit (failed j bad) = hit (implicit j bad)
  ... | hit (passed ok) with nat? (length ts) n
  ...   | no h = hit (argument 0 λ { (supplied _ l _ _) → h l })
  ...   | yes l with spine fs′ (plain n) m [] ts
  ...     | failed j h = hit (argument j λ { (supplied _ _ p _) → h p })
  ...     | passed p with Replace.align s fs′ bs m n
  ...       | failed j h = hit (argument j λ { (supplied _ _ _ q) → h q })
  ...       | passed q = hit (ready (supplied ok l p q))

  private
    complete : ∀ c k → Choice (Verdict (Choice (ℕ × List ℕ × Log)) (Post.Completes s (child c) k))
    complete c forward with agree (child c) (result s)
    ... | no bad = hit (failed miss bad)
    ... | yes e = hit (passed e)
    complete c (continue b us t) with Post.inspect s (child c) b us t
    ... | miss = miss
    ... | hit (failed (j , path , log) bad) = hit (failed (hit (j , path , Post.record-child s (child c) b log)) bad)
    ... | hit (passed e) = hit (passed e)

  decide : ∀ c → Choice (Decision c)
  decide c with prepare c
  ... | miss = miss
  ... | hit (implicit j bad) = hit (denied (family-at j) bad)
  ... | hit (argument j bad) = hit (denied (operand-at j) (bad ∘ fst))
  ... | hit (ready h) with complete c (pending c)
  ...   | miss = miss
  ...   | hit (failed miss bad) = hit (denied (operand-at (width s)) (bad ∘ snd))
  ...   | hit (failed (hit (j , path , log)) bad) = hit (denied (post-at j path) (bad ∘ snd , log))
  ...   | hit (passed e) = hit (valid (h , e))
