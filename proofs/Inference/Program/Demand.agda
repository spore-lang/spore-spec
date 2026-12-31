{-# OPTIONS --safe --without-K #-}

-- Unbounded pure head reduction. Environments implement simultaneous
-- substitutions. Application suspends the actual argument, constructing a
-- record suspends its fields, and opening a field forces just its head.
-- Let, the scrutinee and the current guard are evaluated at the head.
open import Inference.Program.Syntax

module Inference.Program.Demand {Name : Set} (D : Language.Program Name) where

open import Foundation
open Language Name
import Evidence.Matrix as M

mutual
  data Head : Set where
    scalar : Value → Head
    record′ : Pair → Arg → Arg → Head
    case′ : Side → Arg → Head
    function : Term → List Arg → Head

  data Arg : Set where
    now : Head → Arg
    delay : Term → List Arg → Arg

Bindings = List Arg

data Outcome : Set where
  reject : Outcome
  accept : Bindings → Outcome

extend : Bindings → Outcome → Outcome
extend _ reject = reject
extend xs (accept ys) = accept (xs ++ ys)

literal : Bool → Outcome
literal true = accept []
literal false = reject

record Retry : Set where
  constructor retry
  field
    subject : Head
    outer : Bindings
    rest : Rows

data Request : Set where
  force : Arg → Request
  apply : Head → Arg → Request
  select : Retry → Request
  guards : Retry → Tests → Term → Bindings → Request

run : Term → Bindings → Request
run t ρ = force (delay t ρ)

choose : Retry → Tests → Term → Bindings → Outcome → Request
choose r gs t ρ reject = select r
choose r gs t ρ (accept xs) = guards r gs t (xs ++ ρ)

private
  variable
    a : Ty
    f : Name
    t x y : Term
    p q : Pattern
    ρ ξ : Bindings
    i : ℕ
    k : Pair
    s : Side
    b : Bool
    u v w : Head
    r : Retry
    gs : Tests
    bs : Rows
    o : Outcome
    l h : Arg

infix 3 _⇓_
mutual
  data _⇓_ : Request → Head → Set where
    ready : force (now v) ⇓ v
    local : at i ρ ≡ hit l → force l ⇓ v → run (var i) ρ ⇓ v
    num : ∀ {z} → run (integer z) ρ ⇓ scalar (lit z)
    bit′ : run (bit b) ρ ⇓ scalar (flag b)
    unit′ : run sole ρ ⇓ scalar one
    empty′ : run (nil a) ρ ⇓ scalar none
    record-head : run (put k x y) ρ ⇓ record′ k (delay x ρ) (delay y ρ)
    variant : run (inject s a x) ρ ⇓ case′ s (delay x ρ)
    tree-head : ∀ {i} → run (grow a i s x) ρ ⇓ case′ s (delay x ρ)
    lambda : run (lam a t) ρ ⇓ function t ρ
    acquire : run (entry f) ρ ⇓ scalar (global f)
    beta : run t (l ∷ ρ) ⇓ w → apply (function t ρ) l ⇓ w
    delta : run (body (D f)) (l ∷ []) ⇓ w → apply (scalar (global f)) l ⇓ w
    call : run t ρ ⇓ v → apply v (delay x ρ) ⇓ w → run (app t x) ρ ⇓ w
    invoke′ : ∀ {xs} → run (apply-all (entry f) xs) ρ ⇓ w → run (invoke f xs) ρ ⇓ w
    let′ : run x ρ ⇓ u → run t (now u ∷ ρ) ⇓ w → run (let-in x t) ρ ⇓ w
    match′ : run x ρ ⇓ u → select (retry u ρ bs) ⇓ w → run (match x bs) ρ ⇓ w
    row : TestsHead p v o → choose (retry v ρ bs) gs t ρ o ⇓ w →
      select (retry v ρ (arm p gs t bs)) ⇓ w
    commit : run t ρ ⇓ w → guards r done t ρ ⇓ w
    guard : run x ρ ⇓ v → TestsHead p v o → choose r gs t ρ o ⇓ w →
      guards r (check p x gs) t ρ ⇓ w

  -- A neutral literal or tag does not grant a negative result. A
  -- decisive failure on the first field never forces the second.
  data TestsHead : Pattern → Head → Outcome → Set where
    ascribed : TestsHead p v o → TestsHead (annotated a p) v o
    ignore : ∀ {b} → TestsHead (discard b) v (accept [])
    capture : TestsHead bind v (accept (now v ∷ []))
    excluded : ∀ {i xs j} → At i xs → TestsHead (number i) (scalar (other xs j)) reject
    numeral : ∀ {i j} → TestsHead (number i) (scalar (lit j)) (literal (M.matches (M.int i) j))
    truth : ∀ {c} → TestsHead (test b) (scalar (flag c)) (literal (M.matches (M.bool b) c))
    empty-list : TestsHead empty (scalar none) (accept [])
    nonempty : TestsHead empty (record′ item l h) reject
    absent : ∀ {dir} → TestsHead (ordered dir item p q) (scalar none) reject
    different : TestsHead (tag left p) (case′ right l) reject
    different′ : TestsHead (tag right p) (case′ left l) reject
    unwrap : TestsField p l o → TestsHead (tag s p) (case′ s l) o
    short : ∀ {dir j a b} → k ≡ j → Routes dir l h a b → TestsField p a reject →
      TestsHead (ordered dir k p q) (record′ j l h) reject
    both : ∀ {dir j a b} → k ≡ j → Routes dir l h a b →
      TestsField p a (accept ρ) → TestsField q b o →
      TestsHead (ordered dir k p q) (record′ j l h) (extend ρ o)

  -- Unpack just the product spine needed to reach the next column.
  -- All skipped fields remain suspended in the residual product.
  data Routes : FieldOrder → Arg → Arg → Arg → Arg → Set where
    front : Routes direct-order l h l h
    back : Routes reverse-order l h h l
    descend : ∀ {dir f g a b} → force h ⇓ record′ tuple f g → Routes dir f g a b →
      Routes (further dir) l h a (now (record′ tuple l b))

  data TestsField : Pattern → Arg → Outcome → Set where
    skipped : TestsField omitted l (accept [])
    demanded : ¬ (p ≡ omitted) → force l ⇓ v → TestsHead p v o → TestsField p l o

-- Only the projection of a named field invokes match_known. The
-- strict evaluation of an omitted field has no demand derivation here.
private
  omitted? : ∀ p → Dec (p ≡ omitted)
  omitted? omitted = yes refl
  omitted? wild = no λ ()
  omitted? bind = no λ ()
  omitted? empty = no λ ()
  omitted? (annotated _ _) = no λ ()
  omitted? (number _) = no λ ()
  omitted? (test _) = no λ ()
  omitted? (tag _ _) = no λ ()
  omitted? (ordered _ _ _ _) = no λ ()

examine : force l ⇓ v → TestsHead p v o → TestsField p l o
examine {p = p} d t with omitted? p
... | no h = demanded h d t
... | yes refl with t
...   | ignore = skipped

-- A different demand schedule cannot pick another result for a
-- forced head or decide a pattern twice with different bindings.
mutual
  unique : ∀ {j} → j ⇓ v → j ⇓ w → v ≡ w
  unique ready ready = refl
  unique (local p d) (local q e) with trans (sym p) q
  ... | refl = unique d e
  unique num num = refl
  unique bit′ bit′ = refl
  unique unit′ unit′ = refl
  unique empty′ empty′ = refl
  unique record-head record-head = refl
  unique variant variant = refl
  unique tree-head tree-head = refl
  unique lambda lambda = refl
  unique acquire acquire = refl
  unique (beta p) (beta q) = unique p q
  unique (delta p) (delta q) = unique p q
  unique (call p d) (call q e) with unique p q
  ... | refl = unique d e
  unique (invoke′ d) (invoke′ e) = unique d e
  unique (let′ p d) (let′ q e) with unique p q
  ... | refl = unique d e
  unique (match′ p d) (match′ q e) with unique p q
  ... | refl = unique d e
  unique (row p d) (row q e) with deterministic p q
  ... | refl = unique d e
  unique (commit p) (commit q) = unique p q
  unique (guard p a d) (guard q b e) with unique p q
  ... | refl with deterministic a b
  ...   | refl = unique d e

  deterministic : ∀ {o′} → TestsHead p v o → TestsHead p v o′ → o ≡ o′
  deterministic (ascribed p) (ascribed q) = deterministic p q
  deterministic ignore ignore = refl
  deterministic capture capture = refl
  deterministic (excluded _) (excluded _) = refl
  deterministic numeral numeral = refl
  deterministic truth truth = refl
  deterministic empty-list empty-list = refl
  deterministic nonempty nonempty = refl
  deterministic absent absent = refl
  deterministic different different = refl
  deterministic different′ different′ = refl
  deterministic (unwrap {s = left} f) (unwrap g) = field-result f g
  deterministic (unwrap {s = right} f) (unwrap g) = field-result f g
  deterministic (short _ _ _) (short _ _ _) = refl
  deterministic (short _ a f) (both _ b g _) with same-route a b
  ... | refl , refl with field-result f g
  ...   | ()
  deterministic (both _ a f _) (short _ b g) with same-route a b
  ... | refl , refl with field-result f g
  ...   | ()
  deterministic (both _ a f h) (both _ b g k) with same-route a b
  ... | refl , refl with field-result f g | field-result h k
  ...   | refl | refl = refl

  same-route : ∀ {dir a b c d} → Routes dir l h a b → Routes dir l h c d → (a ≡ c) × (b ≡ d)
  same-route front front = refl , refl
  same-route back back = refl , refl
  same-route (descend f a) (descend g b) with unique f g
  ... | refl with same-route a b
  ...   | refl , refl = refl , refl

  field-result : ∀ {o′} → TestsField p l o → TestsField p l o′ → o ≡ o′
  field-result skipped skipped = refl
  field-result skipped (demanded n _ _) = abort (n refl)
  field-result (demanded n _ _) skipped = abort (n refl)
  field-result (demanded _ f a) (demanded _ g b) with unique f g
  ... | refl = deterministic a b

-- A comparison may now demand data below the head. It can never
-- compare two closures by inspecting their captured substitutions.
data Reads (j : Request) : Value → Set where
  atom : ∀ {v} → j ⇓ scalar v → Reads j v
  cell : ∀ {x y} → j ⇓ record′ k l h → Reads (force l) x → Reads (force h) y →
    Reads j (pack k x y)
  side : ∀ {x} → j ⇓ case′ s l → Reads (force l) x → Reads j (wrap s x)

functional : ∀ {j x y} → Reads j x → Reads j y → x ≡ y
functional (atom p) (atom q) with unique p q
... | refl = refl
functional (atom p) (cell q _ _) with unique p q
... | ()
functional (atom p) (side q _) with unique p q
... | ()
functional (cell p _ _) (atom q) with unique p q
... | ()
functional (cell p l r) (cell q x y) with unique p q
... | refl = cong₂ (pack _) (functional l x) (functional r y)
functional (cell p _ _) (side q _) with unique p q
... | ()
functional (side p _) (atom q) with unique p q
... | ()
functional (side p _) (cell q _ _) with unique p q
... | ()
functional (side p l) (side q r) with unique p q
... | refl = cong (wrap _) (functional l r)

-- Read the order of committed rows from the *head* derivation. A
-- caller can discard a recursive argument, force it twice, or defer
-- it until a field is observed. Only a completed guard commits.
private
  next : ℕ → Outcome → ℕ
  next i reject = suc i
  next i (accept _) = i

mutual
  trace : ∀ {j v} → ℕ → j ⇓ v → List ℕ
  trace _ ready = []
  trace _ (local _ d) = trace 0 d
  trace _ num = []
  trace _ bit′ = []
  trace _ unit′ = []
  trace _ empty′ = []
  trace _ record-head = []
  trace _ variant = []
  trace _ tree-head = []
  trace _ lambda = []
  trace _ acquire = []
  trace _ (beta d) = trace 0 d
  trace _ (delta d) = trace 0 d
  trace _ (call p d) = trace 0 p ++ trace 0 d
  trace _ (invoke′ d) = trace 0 d
  trace _ (let′ p d) = trace 0 p ++ trace 0 d
  trace _ (match′ p d) = trace 0 p ++ trace 0 d
  trace i (row {o = o} p d) = inspected p ++ trace (next i o) d
  trace i (commit d) = i ∷ trace 0 d
  trace i (guard {o = o} p h d) = trace 0 p ++ inspected h ++ trace (next i o) d

  inspected : ∀ {p v o} → TestsHead p v o → List ℕ
  inspected (ascribed h) = inspected h
  inspected (unwrap p) = accessed p
  inspected (short _ r p) = visited r ++ accessed p
  inspected (both _ r p q) = visited r ++ accessed p ++ accessed q
  inspected _ = []

  visited : ∀ {dir a b} → Routes dir l h a b → List ℕ
  visited front = []
  visited back = []
  visited (descend d r) = trace 0 d ++ visited r

  accessed : ∀ {p l o} → TestsField p l o → List ℕ
  accessed skipped = []
  accessed (demanded _ d t) = trace 0 d ++ inspected t

rows : ∀ {j v} → Reads j v → List ℕ
rows (atom d) = trace 0 d
rows (cell d l r) = trace 0 d ++ rows l ++ rows r
rows (side d p) = trace 0 d ++ rows p
