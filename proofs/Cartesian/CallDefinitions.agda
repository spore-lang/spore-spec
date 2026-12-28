{-# OPTIONS --safe --without-K --two-level #-}

-- Compile one declaration from left to right. The static context and
-- body do not depend on the call. Each prefix carries a substitution
-- for every classified sequence of actuals admitted at that prefix.
module Cartesian.CallDefinitions where

open import Cartesian.CallReplay hiding (classifier; source)
open import Evidence.Decision using (nat?)
open import Inference.Telescope nat? using
  (Prefix; prefix; Binder; domain; telescope; snoc; module Extension; module Over)
open import Kernel.Elaboration nat? using (module Return; module InContext)
open import Kernel.Spine using (parameter; type-arg; instantiates)
open import Agda.Builtin.Nat using () renaming (_-_ to _∸_)
open import Agda.Primitive using (SSet; SSetω)
import Syntax as K
import Model as M
open K using (_▻_; _[_]; _⟨_⟩; _≈_; U; Id; extend; extend-wk; chain; top; wk)

private
  open Extension using (read; grow; size; bump; name; new-slot; count)

  -- Source indices count forward within each group. In the kernel a
  -- variable counts back across both groups. Search checks the tag too,
  -- so a truncated offset cannot turn an invalid index into a valid one.
  position : ℕ × ℕ → Pattern → Choice ℕ
  position (i , j) (meta n) = hit ((i + j) ∸ suc n)
  position (i , j) (prior n) = hit (j ∸ suc n)
  position ar (_ ∗ p) = position ar p
  position ar _ = miss

  request : List Binder → Pattern → Pattern
  request [] p = p
  request (b ∷ _) _ = domain b

  offset : ℕ × ℕ → List Binder → Pattern → Body → Choice ℕ
  offset ar [] p empty = position ar p
  offset ar [] p (use n) = hit n
  offset ar (b ∷ _) _ _ = position ar (domain b)

module Shape where
  data Kind : SSet where
    element witness : Kind

  data Tag : SSet where
    sort-at : Pattern → Tag
    local-at : Kind → ℕ → Pattern → Pattern → Tag

  data Names : SSet where
    done : Names
    _◁_ : Tag → Names → Names

  shift : Tag → Tag
  shift (sort-at p) = sort-at p
  shift (local-at k i x t) = local-at k (suc i) x t

  older : Names → Names
  older done = done
  older (e ◁ es) = shift e ◁ older es

  self : Pattern → Pattern → Pattern
  self a x = rigid id-type ∗ a ∗ x ∗ x

  -- Search only the small source shape. Each successful step checks
  -- the exact classifier, not just the computed distance.
  mutual
    data Search (a : ℕ × ℕ) (xs : Names) :
        Names → Choice ℕ → Pattern → List Binder → Pattern → Body → SSet where
      instance
        type-param : ∀ {b bs p y} →
          ⦃ _ : Run (bump b a) (sort-at (name b a) ◁ older xs) bs p y ⦄ →
          Search a xs xs miss (rigid type) (b ∷ bs) p y
        value-param : ∀ {q zs b bs p y} →
          ⦃ _ : Run (bump b a) (local-at element 0 (name b a) q ◁ older xs) bs p y ⦄ →
          Search a xs (sort-at q ◁ zs) (hit 0) q (b ∷ bs) p y
        id-param : ∀ {i x t zs b bs p y} →
          ⦃ _ : Run (bump b a) (local-at witness 0 (name b a) (self t x) ◁ older xs) bs p y ⦄ →
          Search a xs (local-at element i x t ◁ zs) (hit 0) (self t x) (b ∷ bs) p y
        list-body : ∀ {t zs} →
          Search a xs (sort-at t ◁ zs) (hit 0) (rigid list ∗ t) [] (rigid list ∗ t) empty
        var-body : ∀ {k i x t zs} →
          Search a xs (local-at k i x t ◁ zs) (hit 0) t [] t (use i)
        skip : ∀ {zs e i q bs p y} → ⦃ _ : Search a xs zs (hit i) q bs p y ⦄ →
          Search a xs (e ◁ zs) (hit (suc i)) q bs p y

    Run : ℕ × ℕ → Names → List Binder → Pattern → Body → SSet
    Run a xs bs p y = Search a xs xs (offset a bs p y) (request bs p) bs p y

  Builds : Program → SSet
  Builds p = Run (0 , 0) done (telescope (signature p)) (result (signature p)) (returns p)

open Shape

module Compile {d} {Δ : K.Ctx d} (T : Code → K.Ty Δ lzero)
    (value : ∀ u → Code → K.Tm Δ (T u))
    (proof : ∀ u x → Code → K.Tm Δ (Id (value u x) (value u x)))
    (Γ : List Code) where
  open Over (infer Γ) using (Has; Feed; stack; assemble; output-type)
  open InContext using (Schema; bind; end)

  -- S ranges over all well-classified actuals for this prefix. They
  -- determine the two source vectors, the reverse stack used by unfold,
  -- and a kernel substitution into the same open formal context.
  record Scope : SSetω where
    constructor scope
    field
      {g} : Level
      Θ : K.Ctx g
      S : Set
      ρ : S → Prefix
      inputs : S → List Code
      σ : S → K.Sub Δ Θ
      arity : ℕ × ℕ
      lengths : ∀ s → size (ρ s) ≡ arity
  open Scope

  record Label (w : Scope) : Set where
    constructor label
    field
      source : Pattern
      actual : S w → Code
      reads : ∀ s → read (ρ w s) source ≡ hit (actual s)
  open Label

  -- Only Valid witness uses these projections. Its sole constructor
  -- fixes the head to Id and requires the same value at each endpoint.
  endpoint : Code → Code
  endpoint (_ ∙ u ∙ x ∙ _) = x
  endpoint t = t

  head-type : Code → Code
  head-type (_ ∙ u ∙ x ∙ _) = u
  head-type t = t

  carrier : Kind → Code → K.Ty Δ lzero
  carrier element t = T t
  carrier witness t = let x = value (head-type t) (endpoint t) in Id x x

  term : ∀ k t → Code → K.Tm Δ (carrier k t)
  term element t = value t
  term witness t = proof (head-type t) (endpoint t)

  -- Only real slots can be read, even though the underlying table
  -- also has an entry for every key outside the finite context.
  data Valid : Kind → Code → SSet where
    is-type : ∀ {u} → hit type ≡ infer Γ u → Valid element u
    is-id : ∀ {u x} → Valid element u → hit u ≡ infer Γ x → Valid witness (id-type ∙ u ∙ x ∙ x)

  record Domain (w : Scope) (k : Kind) : SSetω where
    constructor field-type
    field
      key : Label w
      valid : ∀ s → Valid k (actual key s)
      A : K.Ty (Θ w) lzero
      converts : ∀ s → A [ σ w s ] ≈ carrier k (actual key s)
  open Domain

  record Variable (w : Scope) (k : Kind) : SSetω where
    constructor variable-at
    field
      index : ℕ
      slot classifier : Label w
      located : ∀ s → lookup index (inputs w s) ≡ hit (actual slot s)
      well : ∀ s → Valid k (actual classifier s)
      typed : ∀ s → hit (actual classifier s) ≡ infer Γ (actual slot s)
      {B} : K.Ty (Θ w) lzero
      body : K.Tm (Θ w) B
      selects : ∀ s → Return.Select (use index) (σ w s) body
        (term k (actual classifier s) (actual slot s))
  open Variable

  data Entry (w : Scope) : Tag → SSetω where
    sort : (d : Domain w element) → Entry w (sort-at (source (key d)))
    binding : ∀ {k} (x : Variable w k) →
      Entry w (local-at k (index x) (source (slot x)) (source (classifier x)))

  data Bindings (w : Scope) : Names → SSetω where
    none : Bindings w done
    _▸_ : ∀ {e es} → Entry w e → Bindings w es → Bindings w (e ◁ es)

  -- A proof parameter can refer to any earlier value. Use the
  -- conversion induced by selecting that very value for both endpoints.
  equality : ∀ {w} → Variable w element → Domain w witness
  equality {w} x = field-type idx (λ s → is-id (well x s) (typed x s)) (Id (body x) (body x)) λ s →
    let e = selects x s
        step = Return.reduces e
    in chain (K.sub-Id (σ w s))
      (chain (K.Id-cast (Return.convert e)) (K.Id-cong step step))
    where
      a = classifier x
      l = slot x
      idx : Label w
      idx = label (self (source a) (source l))
        (λ s → id-type ∙ actual a s ∙ actual l s ∙ actual l s)
        λ s → cong₂ _⊛_ (cong₂ _⊛_ (cong (hit id-type ⊛_) (reads a s)) (reads l s)) (reads l s)

  module Extend (w : Scope) (b : Binder) {i} (A₀ : K.Ty (Θ w) i)
      (input : ∀ s (v : Code) → K.Tm Δ (A₀ [ σ w s ])) where
    State = Σ (S w) λ s → Σ Code (Has (ρ w s) b)

    next : Scope
    next = scope (Θ w ▻ A₀) State
      (λ { (s , v , _) → snoc (ρ w s) b v })
      (λ { (s , v , _) → v ∷ inputs w s })
      (λ { (s , v , _) → extend (σ w s) (input s v) })
      (bump b (arity w))
      (λ { (s , v , _) → trans (count (ρ w s) b v) (cong (bump b) (lengths w s)) })

    newest : Label next
    newest = label (name b (arity w)) (λ z → fst (snd z)) λ { (s , v , _) →
      trans (cong (λ a → read (snoc (ρ w s) b v) (name b a)) (sym (lengths w s)))
        (new-slot (ρ w s) b v) }

    classified : ∀ {p} → domain b ≡ p → ∀ z → read (ρ w (fst z)) p ≡ infer Γ (actual newest z)
    classified eq (s , v , _ , e) = trans (cong (read (ρ w s)) (sym eq)) e

    previous : Label w → Label next
    previous x = label (source x) (actual x ∘ fst)
      λ { (s , v , _) → grow (ρ w s) b v (source x) (reads x s) }

    lift : ∀ {t} → Entry w t → Entry next (shift t)
    lift (sort d) = sort (field-type (previous (key d)) (λ z → valid d (fst z)) (A d [ wk ])
      (λ z → chain (extend-wk (σ w (fst z)) (input (fst z) (fst (snd z))) (A d))
        (converts d (fst z))))
    lift (binding {k} x) = binding {k = k} (variable-at (suc (index x)) (previous (slot x))
      (previous (classifier x)) (λ z → located x (fst z))
      (λ z → well x (fst z)) (λ z → typed x (fst z)) (body x ⟨ wk ⟩)
      (λ z → Return.there (input (fst z) (fst (snd z))) (selects x (fst z))))

    weaken : ∀ {ts} → Bindings w ts → Bindings next (older ts)
    weaken none = none
    weaken (e ▸ xs) = lift e ▸ weaken xs

  record Step (w : Scope) (b : Binder) (t : Tag) : SSetω where
    constructor push
    field
      {i} : Level
      parameter-type : K.Ty (Θ w) i
      input : ∀ s (v : Code) → K.Tm Δ (parameter-type [ σ w s ])
    open Extend w b parameter-type input public using (next; weaken)
    field
      latest : Entry next t
    added : ∀ {ts} → Bindings w ts → Bindings next (t ◁ older ts)
    added xs = latest ▸ weaken xs
  open Step

  type-step : ∀ {w} b → domain b ≡ rigid type → Step w b (sort-at (name b (arity w)))
  type-step {w} b eq = push (U lzero) give
    (sort (field-type E.newest (λ z → is-type (E.classified eq z))
      parameter (λ z → instantiates (σ w (fst z)) (T (actual E.newest z)))))
    where
      give = λ s v → type-arg (σ w s) (T v)
      module E = Extend w b (U lzero) give

  term-step : ∀ {w k} b (d : Domain w k) → domain b ≡ source (key d) →
    Step w b (local-at k 0 (name b (arity w)) (source (key d)))
  term-step {w} {k} b d eq = push (A d) give (binding {k = k} (variable-at 0 E.newest
    (E.previous (key d)) (λ _ → refl) (λ z → valid d (fst z))
    (λ z → trans (sym (reads (key d) (fst z))) (E.classified eq z))
    top (λ z → Return.here (converts d (fst z)) (tm (fst z) (actual E.newest z)))))
    where
      tm = λ s v → term k (actual (key d) s) v
      give = λ s v → K.cast (K.rev (converts d s)) (tm s v)
      module E = Extend w b (A d) give

  -- Readback for an arbitrary classified call. The classifier and the
  -- constructor or local address must both agree with the open reduct.
  data Reads (t : Code) (z : Choice Value) : ∀ {A : K.Ty Δ lzero} → K.Tm Δ A → SSetω where
    as-list : ∀ {u} → Valid element u → list ∙ u ≡ t → hit (nil u) ≡ z →
      Reads t z (K.nil {A = T u})
    as-local : ∀ {k u x} → Valid k u → hit u ≡ infer Γ x → u ≡ t → hit (named x) ≡ z →
      Reads t z (term k u x)

  record Definition (w : Scope) (bs : List Binder) (p : Pattern) (y : Body) : SSetω where
    constructor define
    field
      {i} : Level
      {R} : K.Ty (Θ w) i
      fn-body : K.Tm (Θ w) R
      decode : Code → M.Env Δ → Set
      checked : ∀ s → Schema (infer Γ) decode p y (ρ w s) bs (σ w s) fn-body
      accurate : ∀ s {τ} (ds : Feed (ρ w s) bs τ) t (e : read τ p ≡ hit t) →
        Reads t (unfold Γ y (stack bs ds (inputs w s)) t)
          (InContext.Compiled.reduced (InContext.apply-feed (infer Γ) decode (checked s) ds e))
  open Definition

  elt : Code → Code
  elt (_ ∙ a) = a
  elt t = t

  bind-one : ∀ {w b bs p y t} (e : Step w b t) → Definition (next e) bs p y → Definition w (b ∷ bs) p y
  bind-one e decl = define (K.lam (fn-body decl)) (decode decl)
    (λ s → bind (λ v _ → input e s v) λ v h → checked decl (s , v , h))
    (λ { s (v , h , ds) → accurate decl (s , v , h) ds })

  finish : ∀ {w} (l : Label w) s {τ t} → ρ w s ≡ τ → read τ (source l) ≡ hit t →
    actual l s ≡ t
  finish {w} l s h e = inj (trans (sym (reads l s))
    (trans (cong (λ a → read a (source l)) h) e))

  empty-list : ∀ {w} (d : Domain w element) →
    Definition w [] (rigid list ∗ source (key d)) empty
  empty-list {w} d = define K.nil meaning
    (λ s → end (Return.nil (converts d s)) (λ t e → cong meaning (finish l s refl e)))
    (λ s ds t e → let eq = finish l s ds e in
      as-list (valid d s) eq (cong (unfold Γ empty (inputs w s)) eq))
    where
      meaning = λ t → M.interpret (K.List (T (elt t)))
      l : Label w
      l = label (rigid list ∗ source (key d)) (λ s → list ∙ actual (key d) s)
        (λ s → cong (hit list ⊛_) (reads (key d) s))

  returned-slot : ∀ {w k} (x : Variable w k) →
    Definition w [] (source (classifier x)) (use (index x))
  returned-slot {w} {k} x = define (body x) meaning
    (λ s → end (selects x s) (λ t e → cong meaning (finish (classifier x) s refl e)))
    (λ s ds t e → let eq = finish (classifier x) s ds e in
      as-local (well x s) (typed x s) eq
        (sym (unfold-variable Γ (index x) (inputs w s) t (actual (slot x) s)
          (located x s) (trans (cong hit (sym eq)) (typed x s)))))
    where meaning = λ t → M.interpret (carrier k t)

  compile : ∀ {w xs zs n q bs p y} → Search (arity w) xs zs n q bs p y →
    Bindings w xs → Bindings w zs → request bs p ≡ q → Definition w bs p y
  compile {w} (type-param {b} ⦃ r ⦄) xs _ eq =
    let e = type-step {w} b eq
        ctx = added e xs
    in bind-one e (compile r ctx ctx refl)
  compile (value-param {b = b} ⦃ r ⦄) xs (sort d ▸ _) eq =
    let e = term-step b d eq
        ctx = added e xs
    in bind-one e (compile r ctx ctx refl)
  compile (id-param {b = b} ⦃ r ⦄) xs (binding x ▸ _) eq =
    let e = term-step b (equality x) eq
        ctx = added e xs
    in bind-one e (compile r ctx ctx refl)
  compile list-body _ (sort d ▸ _) _ = empty-list d
  compile var-body _ (binding x ▸ _) _ = returned-slot x
  compile (skip ⦃ step ⦄) xs (_ ▸ zs) = compile step xs zs

  start : Scope
  start = scope Δ ⊤ (λ _ → prefix [] []) (λ _ → []) (λ _ → K.ident) (0 , 0) (λ _ → refl)

  build : ∀ {p} → Builds p → Realization Γ p
  build plan = let decl = compile {start} plan none none refl in realize (decode decl) (checked decl tt)

  -- The source observation and the kernel reduct below come from the
  -- same call derivation. There is no Rust observation in the premises.
  readback : ∀ p → ⦃ plan : Builds p ⦄ → ∀ key a want
    (d : In.Apply.Derivation (infer Γ) (signature p) a want) →
    let c = Query.call Γ key p a want d
    in Reads (specialized c) (reduced c) (Application.reduced (build {p} plan) a (want , d))
  readback p ⦃ plan ⦄ key a want d =
    accurate (compile {start} plan none none refl) tt (assemble (signature p) a want d)
      _ (output-type (signature p) a want d)
