{-# OPTIONS --safe --without-K --two-level #-}

-- Recursive bidirectional checking. All projections in a node come
-- from its children and the same telescope solver as a single call.
module Cartesian.Expression where

open import Cartesian.CallReplay public
open import Cartesian.CallContext using (Elaborated)
open import Agda.Primitive using (SSet)
open import Inference.Rule
open import Cartesian.Decision using (and?)
import Inference.Conversion as C
open import Cartesian.ExpressionTrace public using (Entry; entry; All; Occurs; recover)
open import Inference.Decoration using (form; reads; []ᵛ; _∷ᵛ_)
import Inference.Decoration as D
View : Types → Code → Set
View ν = D.View {Entry ν}
open C public using (name; _·_; delta) renaming (Term to Tree)
open import Evidence.Decision using (nat?)
open import Inference.Telescope nat? using (reverse-onto; telescope; module Over)

-- Each global occurrence is resolved before this judgement. The
-- elaboration of its declaration is shared by every use of that global.
mutual
  data Expr : SSet where
    atom : Code → Expr
    list-of : Expr → Expr
    indexed : Expr → Expr → Expr → Expr
    equation : Expr → Expr → Expr
    collection : Actual → Expr
    reflexive : Expr → Expr
    apply : (key : ℕ) → ∀ {p} → Elaborated p → Written → Actual → Expr

  data Written : SSet where
    omitted : Written
    hole : Written → Written
    supply : Expr → Written → Written

  data Actual : SSet where
    end : Actual
    give : Expr → Actual → Actual

pattern brackets = collection end

-- Constructor codes at arities distinct from type formation. Each
-- value retains the actual type argument of its constructor.
self : Code → Code → Code
self u x = id-type ∙ u ∙ x

cons : Code → Code → Code → Code
cons u x xs = list ∙ u ∙ x ∙ xs

data ListValue (u : Code) : Code → Set where
  no-items : ListValue u (nil u)
  more-items : ∀ x xs → ListValue u (cons u x xs)

of-type : Code → Choice Code → Choice Code
of-type t (hit (ref 0)) = hit t
of-type _ _ = miss

classifier-of : ∀ t z {v} → hit v ≡ of-type t z → (v ≡ t) × (hit type ≡ z)
classifier-of t (hit (ref 0)) e = inj e , refl
classifier-of t (hit (ref (suc _))) ()
classifier-of t (hit (_ ∙ _)) ()
classifier-of t miss ()

-- List and Id are themselves small types. The classifier is a
-- structural computation on codes. Its success for an identity code
-- recovers the types of both endpoints; it never compares their values.
private
  guard : ∀ {A : Set} → Dec A → Choice Code
  guard (yes _) = hit type
  guard (no _) = miss

  admit : ∀ {A : Set} (d : Dec A) → A → hit type ≡ guard d
  admit (yes _) _ = refl
  admit (no bad) h = abort (bad h)

  invert : ∀ {A : Set} (d : Dec A) → hit type ≡ guard d → A
  invert (yes h) _ = h
  invert (no _) ()

  same = choice codes

  pair? : ∀ u a b c → Dec ((hit type ≡ a) × (hit u ≡ b) × (hit u ≡ c))
  pair? u a b c = and? (same (hit type) a) (and? (same (hit u) b) (same (hit u) c))

  items? : ∀ u a b c → Dec ((hit type ≡ a) × (hit u ≡ b) × (hit (list ∙ u) ≡ c))
  items? u a b c = and? (same (hit type) a) (and? (same (hit u) b) (same (hit (list ∙ u)) c))

-- Keep the shape of every admissible carrier. The open model folds
-- over this same derivation, so it cannot classify a code differently.
data Structure : Code → Set where
  basic : ∀ i → Structure (ref i)
  list-shape : ∀ {u} → Structure u → Structure (list ∙ u)
  id-shape : ∀ {u} → Structure u → ∀ x y → Structure (id-type ∙ u ∙ x ∙ y)

data Head (Γ : List Code) : Code → Choice Code → Set where
  plain : ∀ {i} → Head Γ (ref i) (infer Γ (ref i))
  small-at : ∀ {v t} → (∀ {u} → hit u ≡ t → u ≡ type) →
    (.(p : hit type ≡ t) → Structure v) → Head Γ v t
  list-value : ∀ u t {z} → ListValue u z → Head Γ z (of-type (list ∙ u) t)
  refl-at : ∀ u x t → Head Γ (self u x) (of-type (id-type ∙ u ∙ x ∙ x) t)
  invalid-at : ∀ {v} → Head Γ v miss

structure : ∀ {Γ x t} → Head Γ x t → .(p : hit type ≡ t) → Structure x
structure (plain {i}) _ = basic i
structure (small-at _ s) p = s p
structure (list-value u t _) p = impossible (fst (classifier-of (list ∙ u) t p))
  where
    impossible : ∀ {x} → .(type ≡ list ∙ u) → Structure x
    impossible ()
structure (refl-at u x t) p = impossible (fst (classifier-of (id-type ∙ u ∙ x ∙ x) t p))
  where
    impossible : ∀ {v} → .(type ≡ id-type ∙ u ∙ x ∙ x) → Structure v
    impossible ()
structure invalid-at ()

private
  only-type : ∀ {A : Set} (d : Dec A) {u} → hit u ≡ guard d → u ≡ type
  only-type (yes _) = inj
  only-type (no _) = λ ()

  guarded : ∀ {A : Set} {Γ v} (d : Dec A) → (.(p : A) → Structure v) → Σ (Choice Code) (Head Γ v)
  guarded d make = guard d , small-at (only-type d) (λ p → make (invert d p))

  classify : ∀ Γ v → Σ (Choice Code) (Head Γ v)
  classify Γ (ref i) = infer Γ (ref i) , plain
  classify Γ (ref 3 ∙ u) = let a , h = classify Γ u in
    guarded (same (hit type) a) (λ p → list-shape (structure h p))
  classify Γ (ref 4 ∙ u ∙ x ∙ y) = let a , h = classify Γ u in
    guarded (pair? u a (fst (classify Γ x)) (fst (classify Γ y)))
      (λ p → id-shape (structure h (fst p)) x y)
  classify Γ (ref 0 ∙ (ref 3 ∙ u)) =
    let t = fst (classify Γ u) in of-type (list ∙ u) t , list-value u t no-items
  classify Γ (ref 3 ∙ u ∙ x ∙ xs) =
    let t = guard (items? u (fst (classify Γ u)) (fst (classify Γ x)) (fst (classify Γ xs)))
    in of-type (list ∙ u) t , list-value u t (more-items x xs)
  classify Γ (ref 4 ∙ u ∙ x) =
    let a = fst (classify Γ x)
        t = guard (pair? u (fst (classify Γ u)) a a)
    in of-type (id-type ∙ u ∙ x ∙ x) t , refl-at u x t
  classify Γ _ = miss , invalid-at

types : List Code → Types
types Γ x = fst (classify Γ x)

head : ∀ Γ x → Head Γ x (types Γ x)
head Γ x = snd (classify Γ x)

module Small (Γ : List Code) where
  private ν = types Γ
  ValidType = λ t → hit type ≡ ν t
  only-list : ∀ u {t} → hit t ≡ ν (list ∙ u) → t ≡ type
  only-list u = only-type (same (hit type) (ν u))
  only-id : ∀ u x y {t} → hit t ≡ ν (id-type ∙ u ∙ x ∙ y) → t ≡ type
  only-id u x y = only-type (pair? u (ν u) (ν x) (ν y))

  list-type : ∀ u → ValidType u → ValidType (list ∙ u)
  list-type u = admit (same (hit type) (ν u))
  element-type : ∀ u → ValidType (list ∙ u) → ValidType u
  element-type u = invert (same (hit type) (ν u))
  nil-value : ∀ u → ValidType u → IsValue ν (list ∙ u) (nil u)
  nil-value u h = list-type u h , cong (of-type (list ∙ u)) h
  item-value : ∀ u x xs → IsValue ν u x → IsValue ν (list ∙ u) xs →
    IsValue ν (list ∙ u) (cons u x xs)
  item-value u x xs h k = fst k , cong (of-type (list ∙ u))
    (admit (items? u (ν u) (ν x) (ν xs)) (fst h , snd h , snd k))

  item-type : ∀ u x xs {t} → hit t ≡ ν (cons u x xs) → t ≡ list ∙ u
  item-type u x xs e = fst (classifier-of (list ∙ u) (guard (items? u (ν u) (ν x) (ν xs))) e)

  elements : ∀ u v x xs → hit (list ∙ u) ≡ ν (cons v x xs) →
    IsValue ν u x × IsValue ν (list ∙ u) xs
  elements u v x xs h =
    let test = items? v (ν v) (ν x) (ν xs)
        q , e = classifier-of (list ∙ v) (guard test) h
        p , a , b = invert test e
    in subst (λ t → IsValue ν t x × IsValue ν (list ∙ t) xs)
      (sym (cong element q)) ((p , a) , list-type v p , b)
    where
      element : Code → Code
      element (_ ∙ t) = t
      element t = t

  id-type-of : ∀ u x y → IsValue ν u x → IsValue ν u y → ValidType (id-type ∙ u ∙ x ∙ y)
  id-type-of u x y h k = admit (pair? u (ν u) (ν x) (ν y)) (fst h , snd h , snd k)
  endpoints : ∀ u x y → ValidType (id-type ∙ u ∙ x ∙ y) → IsValue ν u x × IsValue ν u y
  endpoints u x y h =
    let p , a , b = invert (pair? u (ν u) (ν x) (ν y)) h in (p , a) , (p , b)

  self-type : ∀ u x {t} → hit t ≡ ν (self u x) → (t ≡ id-type ∙ u ∙ x ∙ x) × ValidType (id-type ∙ u ∙ x ∙ x)
  self-type u x = classifier-of (id-type ∙ u ∙ x ∙ x) (ν (id-type ∙ u ∙ x ∙ x))

  refl-value : ∀ u x → IsValue ν u x → IsValue ν (id-type ∙ u ∙ x ∙ x) (self u x)
  refl-value u x h =
    let p = id-type-of u x x h h in p , cong (of-type (id-type ∙ u ∙ x ∙ x)) p

  -- The richer classifier agrees with every positive lookup in the
  -- original caller fragment. In particular it validates both indices
  -- of a local proof using their original, earlier slots.
  private
    extends : ∀ x {u} → hit u ≡ infer Γ x → hit u ≡ ν x
    extends (ref _) h = h
    extends (ref 3 ∙ u) h with infer Γ u in e | h
    ... | hit (ref 0) | p = trans p (list-type u (extends u (sym e)))
    ... | hit (ref (suc _)) | ()
    ... | hit (_ ∙ _) | ()
    ... | miss | ()
    extends (ref 0 ∙ _) ()
    extends (ref 1 ∙ _) ()
    extends (ref 2 ∙ _) ()
    extends (ref (suc (suc (suc (suc _)))) ∙ _) ()
    extends ((_ ∙ _) ∙ _) ()

    lift-slot : ∀ {u x} → Slot Γ u x → IsValue ν u x
    lift-slot {u} {x} (h , k) = extends u h , extends x k

    from-context : ∀ t → Context.Form Γ t → (t ≡ type) ⊎ ValidType t
    from-context _ (inl h) = inl h
    from-context t (inr (inl h)) = inr (extends t h)
    from-context t (inr (inr (eq , l , r))) =
      let u , x , y = parts t in inr (subst ValidType (sym eq)
        (id-type-of u x y (lift-slot {u} {x} l) (lift-slot {u} {y} r)))

  -- Every classified occurrence has a well-formed classifier. The
  -- only exceptional level is the small universe itself.
  regular : Context.Typed [] Γ → ∀ x {t} → hit t ≡ ν x → (t ≡ type) ⊎ ValidType t
  regular ok x = read x (head Γ x) refl
    where
      atom-at : ∀ i {t} → hit t ≡ infer Γ i → (t ≡ type) ⊎ ValidType t
      atom-at i {t} h with origin Γ i | h
      ... | small | e = inl (inj e)
      ... | bound-at j | e = from-context t (Context.classifier-at Γ ok j e)
      ... | unknown | ()

      read : ∀ x {s t} → Head Γ x s → ν x ≡ s → hit t ≡ s → (t ≡ type) ⊎ ValidType t
      read _ (plain {i}) _ e = atom-at (ref i) e
      read _ (small-at label _) _ e = inl (label e)
      read _ (list-value u _ no-items) w e =
        let eq , p = classifier-of (list ∙ u) (ν u) (trans e (sym w))
        in inr (subst ValidType (sym eq) (list-type u p))
      read _ (list-value u _ (more-items a as)) w e =
        let h = trans e (sym w)
            eq = item-type u a as h
            data-ok = elements u u a as (trans (cong hit (sym eq)) h)
        in inr (subst ValidType (sym eq) (fst (snd data-ok)))
      read _ (refl-at u a _) w e = let eq , p = self-type u a (trans e (sym w))
        in inr (subst ValidType (sym eq) p)
      read _ invalid-at _ ()

-- Each checked term retains its classifier *before* conversion. The
-- classifier of a subexpression can supply another expression's inputs.
record Checked (ν : Types) : Set where
  constructor checked
  field
    ty value : Code
    annotation : View ν ty
    expression : View ν value
    classified : ν value ≡ hit ty

  raw = form expression
  normalizes = reads expression
  reduces : C._≈_ raw (C.embed value)
  reduces = C.reduces raw normalizes
open Checked public

checked-call : ∀ {ν c p t xs} → All ν (delta c p t xs) → Checked ν
checked-call {c = c} {p} {t} {xs} h =
  let e , u , _ = h
  in checked (specialized c) (Entry.result-value e)
    (D.view t (Entry.result-type e) u)
    (D.view (delta c p t xs) (Entry.computes e) h) (Entry.classified e)

-- A hint may itself contain applications. Keep their representatives
-- when the result pattern captures a subexpression of that hint.
record Hint (ν : Types) : Set where
  constructor hint
  field
    goal : Choice Code
    origin-of : D.Option {Entry ν} goal
open Hint public

expecting : ∀ {ν} → Choice Code → Hint ν
expecting t = hint t (D.bundle t)

by : ∀ {ν t} → View ν t → Hint ν
by {t = t} v = hint (hit t) v

synth : ∀ {ν} → Hint ν
synth = expecting miss

record Prefix (ν : Types) : Set where
  constructor prefix
  field
    equations : List Equation
    origins : D.Origins {Entry ν} equations
open Prefix public

initial : ∀ {ν} → Prefix ν
initial = prefix [] tt

private
  variable
    ν : Types
    X : Set

  supplied-code : Choice (Checked ν) → Choice Code
  supplied-code miss = miss
  supplied-code (hit v) = hit (value v)

  given : ∀ (xs : List (Checked ν)) → D.Vector {Entry ν} (map value xs)
  given [] = []ᵛ
  given (x ∷ xs) = expression x ∷ᵛ given xs

-- A written argument or a previous operand can close the next domain.
-- Ordinary nested calls synthesize independently for an open pattern.
advice : Prefix ν → List (Checked ν) → Pattern → Hint ν
advice (prefix qs os) xs (meta i) = hint (source i qs) (D.from i qs os)
advice qs xs (prior i) = hint (lookup i (map value xs)) (D.entry i (given xs))
advice qs xs (rigid t) = expecting (hit t)
advice qs xs (p ∗ q) =
  let hint a x = advice qs xs p
      hint b y = advice qs xs q
  in hint (a ⊛ b) (D.join a b x y)

domain : Prefix ν → List (Checked ν) → List Pattern → Hint ν
domain _ _ [] = synth
domain qs xs (p ∷ _) = advice qs xs p

tail : List X → List X
tail [] = []
tail (_ ∷ xs) = xs

extend : Prefix ν → ℕ → List Pattern → Checked ν → Prefix ν
extend (prefix qs os) i [] v = prefix (qs ++ invalid ∷ []) (D.append qs (invalid ∷ []) os tt)
extend (prefix qs os) i (p ∷ _) v =
  let rs = match (meta i) [] (value v) ∷ match p [] (ty v) ∷ []
  in prefix (qs ++ rs) (D.append qs rs os (expression v , annotation v , tt))

-- Literals consume provisional solutions. In particular keep([])
-- and keep(empty()) do not acquire the same checking rule.
-- A projection/call still sees the original domain.
propose : Prefix ν → Pattern → Hint ν → Prefix ν
propose qs _ (hint miss _) = qs
propose (prefix qs os) p (hint (hit t) a) =
  let rs = match p [] t ∷ []
  in prefix (qs ++ rs) (D.append qs rs os (a , tt))

operand-goal : Expr → Prefix ν → Prefix ν → List (Checked ν) → List Pattern → Hint ν
operand-goal (collection _) qs preview = domain preview
operand-goal _ qs preview = domain qs

-- The implicit carrier of refl is a meta as well. The expression
-- being checked must supply its own type unless it needs a hint.
witness-goal : Expr → Hint ν → Hint ν
witness-goal (collection _) carrier = carrier
witness-goal _ _ = synth

id-form : ∀ {a b c} → View ν a → View ν b → View ν c → View ν (id-type ∙ a ∙ b ∙ c)
id-form u x y = D.app (D.app (D.app (D.literal id-type) u) x) y

-- Use the expected identity's carrier, retaining its unreduced
-- indices. Type compatibility is checked separately by base.
refl-carrier : Hint ν → Hint ν
refl-carrier (hint (hit (ref 4 ∙ _ ∙ _ ∙ _)) t) =
  by (snd (D.split (fst (D.split (fst (D.split t))))))
refl-carrier _ = synth

prefer : ∀ {t} → Hint ν → View ν t → View ν t
prefer (hint miss _) v = v
prefer {t = t} (hint (hit u) a) v with codes u t
... | yes h = D.pin (cong hit h) a
... | no _ = v

private
  -- The solver asks for the classifier from the caller. At a child,
  -- recover precisely its proven (possibly unnormalized) classifier.
  static : ∀ {ν} i ps (ws : List (Choice (Checked ν))) →
    D.Origins {Entry ν} (In.written-at ν i ps (map supplied-code ws))
  static _ [] [] = tt
  static _ [] (_ ∷ _) = tt
  static _ (_ ∷ _) [] = tt
  static i (_ ∷ ps) (miss ∷ ws) = static (suc i) ps ws
  static {ν} i (p ∷ ps) (hit v ∷ ws) with ν (value v) | classified v
  ... | miss | ()
  ... | hit t | e = expression v , D.pin (sym e) (annotation v) , static (suc i) ps ws

  supplied-forms : ∀ {ν} ps (ws : List (Choice (Checked ν))) →
    D.Origins {Entry ν} (In.supplied ν ps (map supplied-code ws))
  supplied-forms ps [] = tt
  supplied-forms ps ws@(_ ∷ _) = static 0 ps ws

  operand-forms : ∀ {ν} zs ps (xs : List (Checked ν)) →
    D.Origins {Entry ν} (In.operands ν zs ps (map value xs))
  operand-forms _ [] [] = tt
  operand-forms _ [] (_ ∷ _) = tt
  operand-forms _ (_ ∷ _) [] = tt
  operand-forms {ν} zs (p ∷ ps) (v ∷ vs) with ν (value v) | classified v
  ... | miss | ()
  ... | hit t | e = D.pin (sym e) (annotation v) , operand-forms (zs ++ value v ∷ []) ps vs

  empty-value : ∀ ν xs t {v} → unfold ν empty xs t ≡ hit v → hit (C.blank t) ≡ hit v
  empty-value ν xs (ref _) ()
  empty-value ν xs (ref 0 ∙ _) ()
  empty-value ν xs (ref 1 ∙ _) ()
  empty-value ν xs (ref 2 ∙ _) ()
  empty-value ν xs (ref 3 ∙ _) e = e
  empty-value ν xs (ref (suc (suc (suc (suc _)))) ∙ _) ()
  empty-value ν xs ((_ ∙ _) ∙ _) ()

record Children (ν : Types) : Set where
  constructor children
  field
    explicit : List (Choice (Checked ν))
    ordinary : List (Checked ν)

  arguments = args (map supplied-code explicit) (map value ordinary)

module Invoke (ν : Types) (k : ℕ) (p : Program) (xs : Children ν) (want : Hint ν) where
  open Children xs
  open Read ν k p arguments
  private
    f = signature p
    module A₀ = A (goal want)
    open Over ν using (assemble; stack; ordered; output-type)

    result-form : ∀ w → D.Option {Entry ν} w → D.Origins {Entry ν} (A₀.hint w)
    result-form miss _ = tt
    result-form (hit t) v = v , tt

    sources : D.Origins {Entry ν} A₀.constraints
    sources =
      let ps = In.supplied ν (implicit f) (written arguments)
          qs = A₀.hint (goal want)
          rs = In.operands ν [] (slots f) (actuals arguments)
      in D.append ps (qs ++ rs) (supplied-forms (implicit f) explicit)
        (D.append qs rs (result-form (goal want) (origin-of want)) (operand-forms [] (slots f) ordinary))

  solve = rule _ A₀.coherent A₀.check id

  module SolutionOf (d : A₀.Derivation) where
    c = call (goal want) d
    implicit-terms = D.solution (length (implicit f)) A₀.constraints sources (fst d) (fst (snd d))
    ordinary-terms = given ordinary
    stack-terms = D.push ordinary-terms (D.push implicit-terms []ᵛ)
    output-type-form : View ν (specialized c)
    output-type-form = D.obtain (A₀.Returns (fst d))
      (D.instantiate implicit-terms ordinary-terms (result f))
      (output-type f arguments (goal want) d)

    build : Body → Tree
    build b = delta c (program f b) (form output-type-form) (D.terms stack-terms)

    -- Derive reduction from the children and any legal solution.
    -- No test of the raw application against its asserted result.
    normal-form : ∀ {v} → reduced c ≡ hit v → C.normal (build (returns p)) ≡ hit v
    normal-form {v} = proof (returns p)
      where
        feed = assemble f arguments (goal want) d
        vs = stack (telescope f) feed []
        proof : ∀ b → unfold ν b vs (specialized c) ≡ hit v → C.normal (build b) ≡ hit v
        proof empty h = trans (cong (hit type ⊛_) (reads output-type-form))
          (empty-value ν vs (specialized c) h)
        proof (use i) h = trans (D.at-index i stack-terms)
          (trans (cong (lookup i) (sym (ordered (implicit f) (slots f) feed)))
            (projected ν i vs (specialized c) h))

    witnessed : ∀ v → reduced c ≡ hit v → ν v ≡ hit (specialized c) → View ν v
    witnessed v eq h = D.view (build (returns p)) (normal-form eq)
      (entry arguments (goal want) d refl (reads output-type-form)
        (D.forward-index implicit-terms ordinary-terms) v eq h (normal-form eq) ,
        D.proof output-type-form , D.all-terms stack-terms)

    finish : Rule (Checked ν)
    finish = found (reduced c) >>= λ { (v , eq) →
      equal (choice codes) (ν v) (hit (specialized c)) >>= λ h →
        pure (checked (specialized c) v output-type-form (witnessed v eq h) h) }

  run = solve >>= SolutionOf.finish

-- Classifiers of the visible prefix in the ambient context. The
-- position and normal code constrain each representative. In particular
-- a local proof can contribute the unreduced indices of its declaration.
Annotations : Types → List Code → Set
Annotations ν = D.Vector {Entry ν}

record Scope : Set where
  constructor scope
  field
    context : List Code
    annotations : Annotations (types context) context

canonical : List Code → Scope
canonical Γ = scope Γ (literals Γ)
  where
    literals : ∀ ts → Annotations (types Γ) ts
    literals [] = []ᵛ
    literals (t ∷ ts) = D.literal t ∷ᵛ literals ts

module WithPrefix (Γ : List Code) {δ : List Code} (ann : Annotations (types Γ) δ) where
  ν₀ = types Γ
  Result = Checked ν₀

  private
    -- Compound terms must come through their own formation rules.
    from-name : ∀ {x} → Origin x → Choice (Σ Code (View ν₀))
    from-name unknown = miss
    from-name small = hit (type , D.literal type)
    from-name (bound-at j) = at-slot (lookup j δ) (D.entry j ann)
      where
        at-slot : ∀ z → D.Option {Entry ν₀} z → Choice (Σ Code (View ν₀))
        at-slot miss _ = miss
        at-slot (hit t) x = hit (t , x)

    variable-type : Code → Choice (Σ Code (View ν₀))
    variable-type (_ ∙ _) = miss
    variable-type (ref i) = from-name (origin δ (ref i))

    expect : Choice Code → Code → Rule ⊤
    expect miss _ = pure tt
    expect (hit t) u = equal codes t u >>= λ _ → pure tt

    base : Hint ν₀ → ∀ {v t} → View ν₀ v → View ν₀ t → Rule Result
    base want {v} {t} e u = expect (goal want) t >>= λ _ →
      equal (choice codes) (ν₀ v) (hit t) >>= λ h → pure (checked t v u e h)

    record Literal : Set where
      constructor literal
      field
        {element contents} : Code
        tag : View ν₀ element
        items : View ν₀ contents
    open Literal

    empty-sequence : ∀ {u} → View ν₀ u → Literal
    empty-sequence a = literal a (D.app (D.literal type) (D.app (D.literal list) a))

    prepend : Result → Literal → Literal
    prepend x (literal a xs) =
      literal a (D.app (D.app (D.app (D.literal list) a) (expression x)) xs)

    needs-preview : Actual → Bool
    needs-preview end = false
    needs-preview (give brackets _) = true
    needs-preview (give _ es) = needs-preview es

    next : List Pattern → Prefix ν₀ → Result → Prefix ν₀
    next [] qs _ = qs
    next (p ∷ _) qs v = propose qs p (by (annotation v))

    attempt : ∀ {a} {A : Set a} → Rule Result → (Result → A) → A → A
    attempt r yes-case fallback with check r
    ... | no _ = fallback
    ... | yes d = yes-case (Inference.Rule.result r d)

    when : Bool → (Prefix ν₀ → Prefix ν₀) → Prefix ν₀ → Prefix ν₀
    when false _ qs = qs
    when true f qs = f qs

  mutual
    derive : Expr → Hint ν₀ → Rule Result
    derive (atom x) want = known (variable-type x) >>= λ { (_ , u) → base want (D.literal x) u }
    derive (list-of a) want = derive a (expecting (hit type)) >>= λ u →
      base want (D.app (D.literal list) (expression u)) (D.literal type)
    derive (indexed a e f) want = derive a (expecting (hit type)) >>= λ u →
      derive e (by (expression u)) >>= λ x →
      derive f (by (expression u)) >>= λ y →
      base want (id-form (expression u) (expression x) (expression y)) (D.literal type)
    derive (equation e f) want = endpoints e f >>= λ { (x , y) →
      base want (id-form (annotation x) (expression x) (expression y)) (D.literal type) }
    derive (collection es) want = sequence es want >>= λ xs →
      base want (items xs) (D.app (D.literal list) (tag xs))
    derive (reflexive e) want = derive e (witness-goal e (refl-carrier want)) >>= λ v →
      let u = prefer (refl-carrier want) (annotation v)
          t = D.app (D.app (D.literal id-type) u) (expression v)
      in equal (choice codes) (hit type) (ν₀ (ty v)) >>= λ _ →
        base want t (D.app t (expression v))
    derive (apply k {p} _ ws es) want =
      prepare (signature p) ws es want >>= λ args₀ → Invoke.run ν₀ k p args₀ want

    -- infer.rs keeps the first independently synthesized element.
    -- All other elements, including earlier failures to synthesize,
    -- must check at its type. A contextual list supplies the type
    -- directly, even when there are no elements.
    sequence : Actual → Hint ν₀ → Rule Literal
    sequence es (hint (hit (ref 3 ∙ u)) t) = check-items es (snd (D.split t))
    sequence es _ = find-element es

    check-items : Actual → ∀ {u} → View ν₀ u → Rule Literal
    check-items end a = pure (empty-sequence a)
    check-items (give e es) a = derive e (by a) >>= λ v →
      check-items es a >>= λ vs → pure (prepend v vs)

    find-element : Actual → Rule Literal
    find-element end = known miss
    find-element (give e es) = attempt (derive e synth)
      (λ v → check-items es (annotation v) >>= λ vs → pure (prepend v vs))
      (find-element es >>= λ vs → derive e (by (tag vs)) >>= λ v → pure (prepend v vs))

    -- With ~= the left endpoint supplies the classifier of the right.
    endpoints : Expr → Expr → Rule (Result × Result)
    endpoints e f = derive e synth >>= λ x →
      derive f (by (annotation x)) >>= λ y → pure (x , y)

    prepare : Declaration → Written → Actual → Hint ν₀ → Rule (Children ν₀)
    prepare f ws es want =
      supplied 0 (implicit f) initial ws >>= λ { (qs , vs) →
      operands-in (slots f) qs (preview f qs es want) [] es >>= λ xs → pure (children vs xs) }

    -- Like calls.rs, use independently synthesizable siblings, even
    -- later ones, to guide []. The preview gives no evidence of
    -- acceptance. The full pass still checks every child and all
    -- constraints. An unsuccessful probe supplies no constraint.
    preview : Declaration → Prefix ν₀ → Actual → Hint ν₀ → Prefix ν₀
    preview f qs es want = when (needs-preview es) (probe (slots f) es) (propose qs (result f) want)

    probe : List Pattern → Actual → Prefix ν₀ → Prefix ν₀
    probe _ end qs = qs
    probe ps (give (collection _) es) qs = probe (tail ps) es qs
    probe ps (give e es) qs = probe (tail ps) es (attempt (derive e synth) (next ps qs) qs)

    supplied : ℕ → List Pattern → Prefix ν₀ → Written → Rule (Prefix ν₀ × List (Choice Result))
    supplied i ps qs omitted = pure (qs , [])
    supplied i ps qs (hole ws) = supplied (suc i) (tail ps) qs ws >>= λ { (rs , vs) →
      pure (rs , miss ∷ vs) }
    supplied i ps qs (supply e ws) = derive e (domain {ν₀} qs [] ps) >>= λ v →
      supplied (suc i) (tail ps) (extend qs i ps v) ws >>= λ { (rs , vs) →
        pure (rs , hit v ∷ vs) }

    operands-in : List Pattern → Prefix ν₀ → Prefix ν₀ → List Result → Actual → Rule (List Result)
    operands-in _ _ _ _ end = pure []
    operands-in ps qs extra xs (give e es) = derive e (operand-goal e qs extra xs ps) >>= λ v →
      operands-in (tail ps) qs (next ps extra v) (xs ++ v ∷ []) es >>= λ vs → pure (v ∷ vs)

  -- Any successful check at a concrete hint recovers the specified
  -- code, even if it obtained a different representative of that type.
  typed : ∀ e {t} (a : View ν₀ t) (d : Valid (derive e (by a))) →
    ty (Inference.Rule.result (derive e (by a)) d) ≡ t
  typed (atom _) a d = sym (fst (fst (snd d)))
  typed (list-of _) a d = sym (fst (fst (snd d)))
  typed (indexed _ _ _) a d = sym (fst (fst (snd (snd (snd d)))))
  typed (equation _ _) a d = sym (fst (fst (snd d)))
  typed (collection _) a d = sym (fst (fst (snd d)))
  typed (reflexive _) a d = sym (fst (fst (snd (snd d))))
  typed (apply k {p} decl ws es) {t} a d =
    let f = signature p
        args₀ = Children.arguments (Inference.Rule.result (prepare f ws es (by a)) (fst d))
        sol = fst (snd d)
    in inj (trans (sym (Over.output-type ν₀ f args₀ (hit t) sol))
      (In.checked-result ν₀ f args₀ t (snd sol)))

  preserves-type : ∀ e {t} (a : View ν₀ t) (d : Valid (derive e (by a))) →
    C._≈_ (form (annotation (Inference.Rule.result (derive e (by a)) d))) (form a)
  preserves-type e a d =
    let v = Inference.Rule.result (derive e (by a)) d
    in C.Compare.complete {form (annotation v)} {form a} (reads (annotation v)) (reads a) (typed e a d)

module InScope (s : Scope) = WithPrefix (Scope.context s) (Scope.annotations s)
