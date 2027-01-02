{-# OPTIONS --safe --without-K #-}

-- Check all instructions, including dead lets and both rows of each
-- result match. Every expression is checked by the same synthesis and
-- spine judgments as a single recursive call.
open import Foundation
open import Inference.Program.Branch
open import Inference.Program.Operands hiding (Context; row; prefix)
import Inference.Program.Transfers as T
import Evidence.Decision as D
open import Evidence.Decision using (Choice; hit; miss)
open import Arithmetic.Natural using (_<_)

module Inference.Program.BranchCheck (s : Signature) (mode : Mode) where

open Typing s
module Call = T.Site s
private
  n = count s
  fs = operations s
  variable
    A : Set
    b : Code A
    x : Expr
    ps : List Expr

-- Neutral payloads and unopened sums have different slot spaces.
-- Let aliases retain the actual expressions used by later domains.
record Scope : Set where
  constructor scope
  field
    targets : List SlotType
    aliases : List Expr
    sums : List (List Expr)
    opened : ℕ → Choice ℕ

  Γ = received n targets

bind : Scope → Expr → Scope
bind (scope ds zs os seen) t = scope ds (zs ++ (expand zs t ∷ [])) os seen

extend : Scope → SlotType → Scope
extend (scope ds zs os seen) τ = scope (ds ++ (τ ∷ [])) (zs ++ (saved (length ds) ∷ [])) os seen

payload : Scope → List Expr → Scope
payload γ ps = extend γ (n , weaken ps)

store : Scope → List Expr → Scope
store (scope ds zs os seen) ps = scope ds zs (os ++ (ps ∷ [])) seen

initial = scope [] [] [] (λ _ → miss)

receive : Mode → Scope → List Expr → Scope
receive direct = payload
receive optional = store

receive-at : Binding → Scope → List Expr → Scope
receive-at (own _) γ ps = receive mode γ ps
receive-at (repeated i) γ ps = bind γ (saved i)

-- Reopening a result aliases its existing payload. Equal target
-- types of two separate requests never suffice to identify them.
remember : (ℕ → Choice ℕ) → ℕ → ℕ → ℕ → Choice ℕ
remember seen j i k with D.nat? k j
... | yes _ = hit i
... | no _ = seen k

expose : Scope → ℕ → Choice ℕ → Scope
expose (scope ds zs os seen) j (hit i) = scope ds (zs ++ (saved i ∷ [])) os seen
expose (scope ds zs os seen) j miss =
  scope (ds ++ ((n , weaken (get [] os j)) ∷ [])) (zs ++ (saved (length ds) ∷ [])) os
    (remember seen j (length ds))

row : Scope → ℕ → Bool → Scope
row γ j true = expose γ j (Scope.opened γ j)
row γ j false = γ

flip : Bool → Bool
flip true = false
flip false = true

HasType : Scope → Expr → ℕ → List Expr → Set
HasType γ t = Derives fs (Scope.Γ γ) (expand (Scope.aliases γ) t)

-- No sibling sees the result of another as an input. The specialized
-- target is computed from the actual substitution of that call.
-- Inline requests are fresh slots in the next expression. The first
-- occurrence beyond the already bound prefix must be this request,
-- exactly once. Following definitions cannot reuse its private slot.
private
  mutual
    uses : Expr → List ℕ
    uses (saved i) = i ∷ []
    uses (use _ ts) = uses-all ts
    uses _ = []

    uses-all : List Expr → List ℕ
    uses-all [] = []
    uses-all (x ∷ xs) = uses x ++ uses-all xs

  later : Code A → List ℕ
  later (give t) = uses t
  later (define t b) = uses t ++ later b
  later (request _ _ _ b) = later b
  later nothing = []
  later (give-sum _) = []
  later (bind-from _ _ _ l r b) = uses l ++ uses r ++ later b
  later (inspect-from _ _ _ l r) = later l ++ later r

  fresh : ℕ → List ℕ → Bool
  fresh i [] = true
  fresh i (x ∷ xs) with D.nat? i x
  ... | yes _ = false
  ... | no _ = fresh i xs

  once : ℕ → List ℕ → List ℕ → Bool
  once i [] _ = false
  once i (x ∷ xs) ys with fits (suc x) i
  ... | yes _ = once i xs ys
  ... | no _ with D.nat? i x
  ...   | yes _ = fresh i (xs ++ ys)
  ...   | no _ = false

  located : ℕ → Code A → Bool
  located i (embedded _ _ b) = located i b
  located i (give t) = once i (uses t) []
  located i (define t b) = once i (uses t) (later b)
  located i _ = false

  placement : Mode → Placement → Scope → Code A → Bool
  placement _ let-bound _ _ = true
  placement direct inserted γ b = located (length (Scope.aliases γ)) b
  placement optional inserted γ (give-sum j) with D.nat? (length (Scope.sums γ)) j
  ... | yes _ = true
  ... | no _ = false
  placement optional inserted _ _ = false

  checked-place : ∀ (b : Bool) → Choice (b ≡ true)
  checked-place true = hit refl
  checked-place false = miss

  observed : Placement → List Expr → T.Log
  observed let-bound ps = (n , ps) ∷ []
  observed inserted _ = []

-- A match-bound value is inferred from the first row. Its type can
-- depend on older values but no fresh row-local binder may escape.
mutual
  Visible : ℕ → Expr → Set
  Visible m (saved i) = i < m
  Visible m (use _ ts) = ClosedAt m ts
  Visible _ _ = ⊤

  ClosedAt : ℕ → List Expr → Set
  ClosedAt m [] = ⊤
  ClosedAt m (t ∷ ts) = Visible m t × ClosedAt m ts

private
  mutual
    visible : ∀ m t → Dec (Visible m t)
    visible m (saved i) = fits (suc i) m
    visible m (use _ ts) = closed-at m ts
    visible m (arg _) = yes tt
    visible m absent = yes tt

    closed-at : ∀ m ts → Dec (ClosedAt m ts)
    closed-at m [] = yes tt
    closed-at m (t ∷ ts) with visible m t | closed-at m ts
    ... | yes h | yes p = yes (h , p)
    ... | no bad | _ = no (bad ∘ fst)
    ... | _ | no bad = no (bad ∘ snd)

inferred : Scope → Expr → SlotType
inferred γ t with infer fs (Scope.Γ γ) (expand (Scope.aliases γ) t)
... | yes (i , ps , _) = i , ps
... | no _ = 0 , []

Target : Scope → Expr → SlotType → Set
Target γ t τ = HasType γ t (fst τ) (snd τ)

-- The checker tests free names *before* conversion. Reopening an
-- already known payload can make the two witnesses convertible without
-- making a fresh name available outside its row. Only an application
-- can introduce row-local references into the result indices. Bound
-- variables carry a type from the prefix, or the subject's payload.
written : Expr → List Expr
written (use j ts) with at fs j
... | hit f = Symbolic.values ts (indices f)
... | miss = []
written _ = []

RowType : Scope → Scope → Expr → Set
RowType outer-scope γ t = Target γ t (inferred γ t) ×
  ClosedAt (length (Scope.aliases outer-scope)) (written t) ×
  ClosedAt (length (Scope.targets outer-scope)) (snd (inferred γ t))

Checked : Scope → Code A → Set
Checked γ (give t) = HasType γ t n (weaken (result s))
Checked γ nothing = mode ≡ optional
Checked γ (give-sum j) = (mode ≡ optional) × (j < length (Scope.sums γ)) ×
  (get [] (Scope.sums γ) j ≡ result s)
Checked γ (bind-from _ j p l r b) =
  let δ = row γ j p
      ξ = row γ j (flip p)
  in (mode ≡ optional) × (j < length (Scope.sums γ)) × RowType γ δ l × RowType γ ξ r ×
    (inferred δ l ≡ inferred ξ r) × Checked (extend γ (inferred δ l)) b
Checked γ (define t b) = (Σ ℕ λ j → Σ (List Expr) (HasType γ t j)) × Checked (bind γ t) b
Checked γ (request p _ c b) = Call.Supplied c ×
  ((pending c ≡ forward) × (placement mode (style p) γ b ≡ true)) × Checked (receive-at p γ (Call.child c)) b
Checked γ (inspect-from _ j p l r) = (mode ≡ optional) × (j < length (Scope.sums γ)) ×
  Checked (row γ j p) l × Checked (row γ j (flip p)) r

-- A failure carries the source path, the nested argument and the
-- synthesized prefix ending at that argument. An unsupported source
-- projection produces no evidence, positive or negative.
Fault = List ℕ × Failure

data Reading (P : Set) : Set where
  accepted : T.Log → P → Reading P
  rejected : Fault → T.Log → ¬ P → Reading P
  unavailable : Reading P

private
  variable P Q : Set

  prefix : T.Log → P → Reading Q → Reading (P × Q)
  prefix xs p (accepted ys q) = accepted (xs ++ ys) (p , q)
  prefix xs p (rejected i ys bad) = rejected i (xs ++ ys) (bad ∘ snd)
  prefix xs p unavailable = unavailable

  both-rows : Reading P → Reading Q → Reading (P × Q)
  both-rows (accepted xs p) q = prefix xs p q
  both-rows (rejected i xs bad) _ = rejected i xs (bad ∘ fst)
  both-rows unavailable _ = unavailable

  optional? : Dec (mode ≡ optional)
  optional? = test mode
    where
    test : ∀ m → Dec (m ≡ optional)
    test direct = no λ ()
    test optional = yes refl

  flat : ∀ k → Dec (k ≡ forward)
  flat forward = yes refl
  flat (continue _ _ _) = no λ ()

  -- Before an inserted request is available, its slot is the first
  -- missing subterm of the line. Synthesis up to that point gives the
  -- exact prefix visited before entering the call's arguments.
  focus : List ℕ → Expr → Expr
  focus [] t = t
  focus (i ∷ is) (use _ ts) = focus is (get absent ts i)
  focus (_ ∷ _) _ = absent

  gap : Scope → Expr → Choice T.Log
  gap γ t with T.Read.mismatch s (Scope.Γ γ) (Scope.aliases γ) t
  ... | is , entries with same (focus is t) (saved (length (Scope.aliases γ)))
  ...   | yes _ = hit entries
  ...   | no _ = miss

  before : Placement → Scope → Code A → Choice T.Log
  before let-bound _ _ = hit []
  before inserted γ (embedded _ _ b) = before inserted γ b
  before inserted γ (give t) = gap γ t
  before inserted γ (give-sum _) = hit []
  before inserted γ (define t _) = gap γ t
  before inserted _ _ = miss

  -- A gap must identify a real prefix, including the instantiated
  -- indices at each earlier position. Never truncate a short report.
  insert : T.Log → T.Log → T.Log → Choice T.Log
  insert [] xs ys = hit (xs ++ ys)
  insert ((i , us) ∷ ps) xs ((j , vs) ∷ ys) with D.nat? i j | agree us vs | insert ps xs ys
  ... | yes refl | yes refl | hit zs = hit ((i , us) ∷ zs)
  ... | _ | _ | _ = miss
  insert (_ ∷ _) _ [] = miss

  -- Restore the lexical order of the checker. A preceding failure
  -- can prevent even a well-typed request from being visited.
  record-call : Choice T.Log → T.Log → Reading P → Reading P
  record-call (hit pre) xs (accepted ys h) with insert pre xs ys
  ... | hit zs = accepted zs h
  ... | miss = unavailable
  record-call (hit pre) xs (rejected i ys bad) with insert pre xs ys
  ... | hit zs = rejected i zs bad
  ... | miss = unavailable
  record-call miss _ (rejected i ys bad) = rejected i ys bad
  record-call _ _ _ = unavailable

  module AtLine (path : List ℕ) (γ : Scope) where
    open T.Read s (Scope.Γ γ) (Scope.aliases γ) public
    bad : ∀ t → ¬ P → Reading P
    bad t refute = let args , log = mismatch t in rejected (path , conversion (post-at 0 args)) log refute

    line : ∀ t τ → Reading (Target γ t τ)
    line t (j , ps) with check fs (Scope.Γ γ) (expand (Scope.aliases γ) t) j ps
    ... | no h = bad t h
    ... | yes h = accepted (term t h) h

    -- The branch scope check precedes the outer comparison, even
    -- if the other row has already suggested a different type.
    leave : ∀ outer-scope t → Reading (RowType outer-scope γ t)
    leave δ t with line t (inferred γ t)
    ... | rejected i log bad = rejected i log (bad ∘ fst)
    ... | unavailable = unavailable
    ... | accepted log h with closed-at (length (Scope.aliases δ)) (written t)
    ...   | no bad = rejected (path , escaping) log (bad ∘ (fst ∘ snd))
    ...   | yes q with closed-at (length (Scope.targets δ)) (snd (inferred γ t))
    ...     | yes p = accepted log (h , q , p)
    ...     | no bad = rejected (path , escaping) log (bad ∘ (snd ∘ snd))

  combine : ∀ path (σ τ : SlotType) → Reading P → Reading ((σ ≡ τ) × P)
  combine path (i , ps) (j , qs) k with D.nat? i j | agree ps qs
  ... | yes refl | yes refl = prefix ((i , ps) ∷ []) refl k
  ... | no h | _ = rejected (path , conversion (post-at 0 [])) [] λ p → h (cong fst (fst p))
  ... | _ | no h = rejected (path , conversion (post-at 0 [])) [] λ p → h (cong snd (fst p))

read : List ℕ → (γ : Scope) → (b : Code A) → Reading (Checked γ b)
read path γ (give t) = AtLine.line path γ t (n , weaken (result s))
read path γ (give-sum j) with optional? | fits (suc j) (length (Scope.sums γ))
... | yes a | yes h with agree (get [] (Scope.sums γ) j) (result s)
...   | no bad = rejected (path , conversion (post-at 0 [])) ((n , get [] (Scope.sums γ) j) ∷ []) (bad ∘ (snd ∘ snd))
...   | yes eq = accepted ((n , get [] (Scope.sums γ) j) ∷ []) (a , h , eq)
read path γ (give-sum _) | _ | _ = unavailable
read path γ (bind-from _ j p l r b) with optional? | fits (suc j) (length (Scope.sums γ))
... | yes a | yes h =
  let δ = row γ j p
      ξ = row γ j (flip p)
      τ = inferred δ l
      rhs = path ++ (1 ∷ [])
  in prefix [] a (prefix [] h (both-rows
    (AtLine.leave (path ++ (0 ∷ [])) δ γ l)
    (both-rows (AtLine.leave rhs ξ γ r)
      (combine rhs τ (inferred ξ r) (read (path ++ (2 ∷ [])) (extend γ τ) b)))))
... | _ | _ = unavailable
read path γ nothing with optional?
... | no _ = unavailable
... | yes h = accepted [] h
read path γ (define t b) with infer fs (Scope.Γ γ) (expand (Scope.aliases γ) t)
... | no h = AtLine.bad path γ t (h ∘ fst)
... | yes (j , ps , h) = prefix (AtLine.term path γ t h) (j , ps , h)
  (read (path ++ (0 ∷ [])) (bind γ t) b)
read path γ (request p ts c b)
  with Call.prepare c | flat (pending c) | checked-place (placement mode (style p) γ b) | before (style p) γ b
... | hit (Call.ready h) | yes e | hit here′ | pre =
  record-call pre (Call.fields c ++ observed (style p) (Call.child c))
    (prefix [] h (prefix [] (e , here′) (read (path ++ (0 ∷ [])) (receive-at p γ (Call.child c)) b)))
... | hit (Call.implicit j bad) | _ | _ | hit pre =
  rejected (path , conversion (family-at j)) pre (λ h → bad (Call.family-ok (fst h)))
... | hit (Call.argument j bad) | _ | _ | hit pre =
  rejected (path , conversion (operand-at j)) (pre ++ Call.attempted c j) (bad ∘ fst)
... | _ | _ | _ | _ = unavailable
read path γ (inspect-from _ j p l r) with optional? | fits (suc j) (length (Scope.sums γ))
... | yes a | yes h = prefix [] a (prefix [] h (both-rows
    (read (path ++ (0 ∷ [])) (row γ j p) l)
    (read (path ++ (1 ∷ [])) (row γ j (flip p)) r)))
... | _ | _ = unavailable
