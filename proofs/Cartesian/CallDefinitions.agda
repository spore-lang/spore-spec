{-# OPTIONS --safe --without-K --two-level #-}

-- Compile one declaration from left to right. The static context and
-- body do not depend on the call. Each prefix carries a substitution
-- for every classified sequence of actuals admitted at that prefix.
module Cartesian.CallDefinitions where

open import Cartesian.CallReplay hiding (classifier; source)
open import Cartesian.CallLocals using (unique)
open import Cartesian.Decision using (and?)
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

  -- The classifier of an element records the position of the type
  -- binder. Two endpoints must refer to that same binder even when
  -- two different types happen to coincide at a particular call.
  data Address : SSet where
    here : Address
    up : Address → Address

  data Role : Kind → SSet where
    member : Address → Role element
    equation : Role witness

  data Tag : SSet where
    sort-at : Address → Pattern → Tag
    local-at : ∀ {k} → Role k → ℕ → Pattern → Pattern → Tag

  data Names : SSet where
    done : Names
    _◁_ : Tag → Names → Names

  raise : ∀ {k} → Role k → Role k
  raise (member j) = member (up j)
  raise equation = equation

  shift : Tag → Tag
  shift (sort-at j p) = sort-at (up j) p
  shift (local-at r i x t) = local-at (raise r) (suc i) x t

  older : Names → Names
  older done = done
  older (e ◁ es) = shift e ◁ older es

  identity : Pattern → Pattern → Pattern → Pattern
  identity a x y = rigid id-type ∗ a ∗ x ∗ y

  -- The ordinary search below locates the right endpoint. Independently
  -- check the left endpoint, which may precede, follow or coincide with it.
  data Find (j : Address) (x t : Pattern) : Names → Choice ℕ → SSet where
    instance
      found : ∀ {i zs} → Find j x t (local-at (member j) i x t ◁ zs) (hit 0)
      past : ∀ {e zs i} → ⦃ _ : Find j x t zs (hit i) ⦄ → Find j x t (e ◁ zs) (hit (suc i))

  mutual
    data Search (a : ℕ × ℕ) (xs : Names) :
        Names → Choice ℕ → Pattern → List Binder → Pattern → Body → SSet where
      instance
        type-param : ∀ {b bs p y} →
          ⦃ _ : Run (bump b a) (sort-at here (name b a) ◁ older xs) bs p y ⦄ →
          Search a xs xs miss (rigid type) (b ∷ bs) p y
        value-param : ∀ {j q zs b bs p y} →
          ⦃ _ : Run (bump b a) (local-at (member (up j)) 0 (name b a) q ◁ older xs) bs p y ⦄ →
          Search a xs (sort-at j q ◁ zs) (hit 0) q (b ∷ bs) p y
        id-param : ∀ {i j x y t zs b bs p z} →
          ⦃ _ : Find j x t xs (position a x) ⦄ →
          ⦃ _ : Run (bump b a) (local-at equation 0 (name b a) (identity t x y) ◁ older xs) bs p z ⦄ →
          Search a xs (local-at (member j) i y t ◁ zs) (hit 0) (identity t x y) (b ∷ bs) p z
        list-body : ∀ {j t zs} →
          Search a xs (sort-at j t ◁ zs) (hit 0) (rigid list ∗ t) [] (rigid list ∗ t) empty
        var-body : ∀ {k} {r : Role k} {i x t zs} →
          Search a xs (local-at r i x t ◁ zs) (hit 0) t [] t (use i)
        skip : ∀ {zs e i q bs p y} → ⦃ _ : Search a xs zs (hit i) q bs p y ⦄ →
          Search a xs (e ◁ zs) (hit (suc i)) q bs p y

    Run : ℕ × ℕ → Names → List Binder → Pattern → Body → SSet
    Run a xs bs p y = Search a xs xs (offset a bs p y) (request bs p) bs p y

  Builds : Program → SSet
  Builds p = Run (0 , 0) done (telescope (signature p)) (result (signature p)) (returns p)

open Shape

module Compile {level} {Δ : K.Ctx level} (Γ : List Code) (T : Code → K.Ty Δ lzero)
    (value : ∀ u x → Slot Γ u x → K.Tm Δ (T u))
    (proof : ∀ u x y h k q → About Γ u x y q →
      K.Tm Δ (Id (value u x h) (value u y k))) where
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

  -- Only a well-classified reference can supply a kernel term.
  data Valid : Kind → Code → SSet where
    is-type : ∀ {u} → hit type ≡ infer Γ u → Valid element u
    is-id : ∀ {u x y} → Slot Γ u x → Slot Γ u y → Valid witness (id-type ∙ u ∙ x ∙ y)

  carrier : ∀ {k t} → Valid k t → K.Ty Δ lzero
  carrier (is-type {u} _) = T u
  carrier (is-id {u} {x} {y} h k) = Id (value u x h) (value u y k)

  term : ∀ {k t} (a : Valid k t) x → hit t ≡ infer Γ x → K.Tm Δ (carrier a)
  term (is-type {u} p) x e = value u x (p , e)
  term (is-id {u} {x} {y} h k) = proof u x y h k

  -- The open meaning of a result must depend only on its code, not
  -- the particular prefix that supplied its classification.
  endpoints : ∀ u x y → Dec (Slot Γ u x × Slot Γ u y) → M.Env Δ → Set
  endpoints u x y (yes (h , k)) = M.interpret (Id (value u x h) (value u y k))
  endpoints u x y (no _) _ = ⊥

  meaning : Kind → Code → M.Env Δ → Set
  meaning element t = M.interpret (T t)
  meaning witness t =
    let u , x , y = parts t in endpoints u x y (and? (slot? Γ u x) (slot? Γ u y))

  endpoint-meaning : ∀ u x y h k d →
    M.interpret (Id (value u x h) (value u y k)) ≡ endpoints u x y d
  endpoint-meaning u x y h k (no bad) = abort (bad (h , k))
  endpoint-meaning u x y h k (yes (l , r)) = cong₂ (λ a b → M.interpret (Id (value u x a) (value u y b)))
    (unique {Γ} {u} {x} h l) (unique {Γ} {u} {y} k r)

  represents : ∀ {k t} (p : Valid k t) → M.interpret (carrier p) ≡ meaning k t
  represents (is-type _) = refl
  represents (is-id {u} {x} {y} h k) = endpoint-meaning u x y h k (and? (slot? Γ u x) (slot? Γ u y))

  record Domain (w : Scope) (k : Kind) : SSetω where
    constructor field-type
    field
      key : Label w
      valid : ∀ s → Valid k (actual key s)
      A : K.Ty (Θ w) lzero
      converts : ∀ s → A [ σ w s ] ≈ carrier (valid s)
  open Domain

  record Variable {w : Scope} {k : Kind} (d : Domain w k) : SSetω where
    constructor variable-at
    field
      index : ℕ
      slot : Label w
      located : ∀ s → lookup index (inputs w s) ≡ hit (actual slot s)
      typed : ∀ s → hit (actual (key d) s) ≡ infer Γ (actual slot s)
      body : K.Tm (Θ w) (A d)
      selects : ∀ s → Return.Select (use index) (σ w s) body
        (term (valid d s) (actual slot s) (typed s)) (converts d s)
  open Variable

  -- The registry records the weakened domain once at each type
  -- position. A variable refers back to it, including its conversion.
  data Cell (w : Scope) : SSetω where
    vacant : Cell w
    stored : Domain w element → Cell w

  Registry : Scope → SSetω
  Registry w = Address → Cell w

  data Contains {w} (d : Domain w element) : Cell w → SSetω where
    holds : Contains d (stored d)

  data Link {w} (c : Registry w) : ∀ {k} → Domain w k → Role k → SSetω where
    linked : ∀ {j d} → Contains d (c j) → Link c d (member j)
    independent : ∀ {d} → Link c d equation

  data Entry {w} (c : Registry w) : Tag → SSetω where
    sort : ∀ {j} (d : Domain w element) → Contains d (c j) → Entry c (sort-at j (source (key d)))
    binding : ∀ {k} {r : Role k} {d : Domain w k} (x : Variable d) → Link c d r →
      Entry c (local-at r (index x) (source (slot x)) (source (key d)))

  data Bindings {w} (c : Registry w) : Names → SSetω where
    none : Bindings c done
    _▸_ : ∀ {e es} → Entry c e → Bindings c es → Bindings c (e ◁ es)

  pair-type : ∀ u x y → Valid element u → hit u ≡ infer Γ x → hit u ≡ infer Γ y →
    Valid witness (id-type ∙ u ∙ x ∙ y)
  pair-type u x y (is-type p) h k = is-id (p , h) (p , k)

  pair-cong : ∀ u x y (p : Valid element u) h k {a b : K.Tm Δ (carrier p)} →
    K._≃_ a (term p x h) → K._≃_ b (term p y k) → Id a b ≈ carrier (pair-type u x y p h k)
  pair-cong u x y (is-type _) h k = K.Id-cong

  -- Select both endpoints using the conversion of the shared domain.
  equality : ∀ {w} {d : Domain w element} → Variable d → Variable d → Domain w witness
  equality {w} {d} x y = field-type idx valid-id (Id (body x) (body y)) λ s →
    chain (K.sub-Id (σ w s))
      (chain (K.Id-cast (converts d s)) (pair-cong (actual a s) (actual l s) (actual r s)
        (valid d s) (typed x s) (typed y s) (Return.reduces (selects x s)) (Return.reduces (selects y s))))
    where
      a = key d
      l = slot x
      r = slot y
      idx : Label w
      idx = label (identity (source a) (source l) (source r))
        (λ s → id-type ∙ actual a s ∙ actual l s ∙ actual r s)
        λ s → cong₂ _⊛_ (cong₂ _⊛_ (cong (hit id-type ⊛_) (reads a s)) (reads l s)) (reads r s)
      valid-id = λ s → pair-type (actual a s) (actual l s) (actual r s) (valid d s) (typed x s) (typed y s)

  data Endpoint {w} (d : Domain w element) : Pattern → Pattern → SSetω where
    point : (x : Variable d) → Endpoint d (source (slot x)) (source (key d))

  together : ∀ {w} {a b : Domain w element} {c} →
    Contains a c → Contains b c → (x : Variable b) → Endpoint a (source (slot x)) (source (key b))
  together holds holds x = point x

  find : ∀ {w} {c : Registry w} {j x t zs n} {d : Domain w element} →
    Find j x t zs n → Bindings c zs → Contains d (c j) → Endpoint d x t
  find found (binding x (linked h) ▸ _) k = together k h x
  find (past ⦃ f ⦄) (_ ▸ xs) k = find f xs k

  module Extend (w : Scope) (b : Binder) {i} (A₀ : K.Ty (Θ w) i)
      (input : ∀ s v → Has (ρ w s) b v → K.Tm Δ (A₀ [ σ w s ])) where
    State = Σ (S w) λ s → Σ Code (Has (ρ w s) b)

    given = λ (z : State) → input (fst z) (fst (snd z)) (snd (snd z))

    next : Scope
    next = scope (Θ w ▻ A₀) State
      (λ z → snoc (ρ w (fst z)) b (fst (snd z)))
      (λ z → fst (snd z) ∷ inputs w (fst z))
      (λ z → extend (σ w (fst z)) (given z))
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

    weaken-domain : ∀ {k} → Domain w k → Domain next k
    weaken-domain d = field-type (previous (key d)) (λ z → valid d (fst z)) (A d [ wk ])
      (λ z → chain (extend-wk (σ w (fst z)) (given z) (A d)) (converts d (fst z)))

    map-cell : Cell w → Cell next
    map-cell vacant = vacant
    map-cell (stored d) = stored (weaken-domain d)

    record-at : Registry w → Cell next → Registry next
    record-at c a here = a
    record-at c a (up j) = map-cell (c j)

    kept : ∀ {d z} → Contains d z → Contains (weaken-domain d) (map-cell z)
    kept holds = holds

    lift-link : ∀ {k c} {d : Domain w k} {r} a → Link c d r → Link (record-at c a) (weaken-domain d) (raise r)
    lift-link a (linked h) = linked (kept h)
    lift-link a independent = independent

    lift : ∀ {c t} a → Entry c t → Entry (record-at c a) (shift t)
    lift a (sort d h) = sort (weaken-domain d) (kept h)
    lift a (binding x h) = binding (variable-at (suc (index x)) (previous (slot x))
      (λ z → located x (fst z)) (λ z → typed x (fst z)) (body x ⟨ wk ⟩)
      (λ z → Return.there (given z) (selects x (fst z)))) (lift-link a h)

    weaken : ∀ {c ts} a → Bindings c ts → Bindings (record-at c a) (older ts)
    weaken a none = none
    weaken a (e ▸ xs) = lift a e ▸ weaken a xs

  record Step {w : Scope} (c : Registry w) (b : Binder) (t : Tag) : SSetω where
    constructor push
    field
      {i} : Level
      parameter-type : K.Ty (Θ w) i
      input : ∀ s v → Has (ρ w s) b v → K.Tm Δ (parameter-type [ σ w s ])
    open Extend w b parameter-type input public using (next; weaken; record-at)
    field
      cell : Cell next
      latest : Entry (record-at c cell) t
    added : ∀ {ts} → Bindings c ts → Bindings (record-at c cell) (t ◁ older ts)
    added xs = latest ▸ weaken cell xs
  open Step

  type-step : ∀ {w} (c : Registry w) b → domain b ≡ rigid type → Step c b (sort-at here (name b (arity w)))
  type-step {w} c b eq = push (U lzero) give (stored d) (sort d holds)
    where
      give = λ s v (h : Has (ρ w s) b v) → type-arg (σ w s) (T v)
      module E = Extend w b (U lzero) give
      d : Domain E.next element
      d = field-type E.newest (λ z → is-type (E.classified eq z))
        parameter (λ z → instantiates (σ w (fst z)) (T (actual E.newest z)))

  term-step : ∀ {w k} {c : Registry w} {r} b (d : Domain w k) → Link c d r →
    domain b ≡ source (key d) → Step c b (local-at (raise r) 0 (name b (arity w)) (source (key d)))
  term-step {w} b d h eq = push (A d) give vacant (binding
    (variable-at 0 E.newest (λ _ → refl)
      (λ z → classified (fst z) (fst (snd z)) (snd (snd z))) top
      (λ z → Return.here (converts d (fst z)) (tm (fst z) (fst (snd z)) (snd (snd z)))))
    (E.lift-link vacant h))
    where
      classified : ∀ s v → Has (ρ w s) b v → hit (actual (key d) s) ≡ infer Γ v
      classified s v p = trans (sym (reads (key d) s)) (trans (cong (read (ρ w s)) (sym eq)) (snd p))
      tm = λ s v p → term (valid d s) v (classified s v p)
      give = λ s v p → K.cast (K.rev (converts d s)) (tm s v p)
      module E = Extend w b (A d) give

  -- Readback for an arbitrary classified call. The classifier and the
  -- constructor or local address must both agree with the open reduct.
  data Reads (t : Code) (z : Choice Value) : ∀ {A : K.Ty Δ lzero} → K.Tm Δ A → SSetω where
    as-list : ∀ {u} → Valid element u → list ∙ u ≡ t → hit (nil u) ≡ z →
      Reads t z (K.nil {A = T u})
    as-local : ∀ {k u x} (a : Valid k u) (e : hit u ≡ infer Γ x) → u ≡ t → hit (named x) ≡ z →
      Reads t z (term a x e)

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

  bind-one : ∀ {w b bs p y t} {c : Registry w} (e : Step c b t) → Definition (next e) bs p y → Definition w (b ∷ bs) p y
  bind-one e decl = define (K.lam (fn-body decl)) (decode decl)
    (λ s → bind (input e s) λ v h → checked decl (s , v , h))
    (λ { s (v , h , ds) → accurate decl (s , v , h) ds })

  finish : ∀ {w} (l : Label w) s {τ t} → ρ w s ≡ τ → read τ (source l) ≡ hit t →
    actual l s ≡ t
  finish {w} l s h e = inj (trans (sym (reads l s))
    (trans (cong (λ a → read a (source l)) h) e))

  as-type : ∀ {u} (p : Valid element u) {A : K.Ty Δ lzero} → A ≈ carrier p → A ≈ T u
  as-type (is-type _) c = c

  empty-list : ∀ {w} (d : Domain w element) →
    Definition w [] (rigid list ∗ source (key d)) empty
  empty-list {w} d = define K.nil result-type
    (λ s → end (Return.nil (as-type (valid d s) (converts d s))) (λ t e → cong result-type (finish l s refl e)))
    (λ s ds t e → let eq = finish l s ds e in
      as-list (valid d s) eq (cong (unfold Γ empty (inputs w s)) eq))
    where
      result-type = λ t → M.interpret (K.List (T (elt t)))
      l : Label w
      l = label (rigid list ∗ source (key d)) (λ s → list ∙ actual (key d) s)
        (λ s → cong (hit list ⊛_) (reads (key d) s))

  returned-slot : ∀ {w k} {d : Domain w k} (x : Variable d) →
    Definition w [] (source (key d)) (use (index x))
  returned-slot {w} {k} {d} x = define (body x) (meaning k)
    (λ s → end (selects x s) (λ t e → trans (represents (valid d s)) (cong (meaning k) (finish (key d) s refl e))))
    (λ s ds t e → let eq = finish (key d) s ds e in
      as-local (valid d s) (typed x s) eq
        (sym (unfold-variable Γ (index x) (inputs w s) t (actual (slot x) s)
          (located x s) (trans (cong hit (sym eq)) (typed x s)))))

  compile : ∀ {w} {c : Registry w} {xs zs n q bs p y} → Search (arity w) xs zs n q bs p y →
    Bindings c xs → Bindings c zs → request bs p ≡ q → Definition w bs p y
  compile {w} {c} (type-param {b} ⦃ r ⦄) xs _ eq =
    let e = type-step c b eq
        ctx = added e xs
    in bind-one e (compile r ctx ctx refl)
  compile (value-param {b = b} ⦃ r ⦄) xs (sort d h ▸ _) eq =
    let e = term-step b d (linked h) eq
        ctx = added e xs
    in bind-one e (compile r ctx ctx refl)
  compile (id-param {b = b} ⦃ f ⦄ ⦃ r ⦄) xs (binding y (linked h) ▸ _) eq with find f xs h
  ... | point x =
    let e = term-step b (equality x y) independent eq
        ctx = added e xs
    in bind-one e (compile r ctx ctx refl)
  compile list-body _ (sort d _ ▸ _) _ = empty-list d
  compile var-body _ (binding x _ ▸ _) _ = returned-slot x
  compile (skip ⦃ step ⦄) xs (_ ▸ zs) = compile step xs zs

  start : Scope
  start = scope Δ ⊤ (λ _ → prefix [] []) (λ _ → []) (λ _ → K.ident) (0 , 0) (λ _ → refl)

  build : ∀ {p} → Builds p → Realization Γ p
  build plan = let decl = compile {start} {λ _ → vacant} plan none none refl in realize (decode decl) (checked decl tt)

  -- The source observation and the kernel reduct below come from the
  -- same call derivation. There is no Rust observation in the premises.
  readback : ∀ p → ⦃ plan : Builds p ⦄ → ∀ key a want
    (d : In.Apply.Derivation (infer Γ) (signature p) a want) →
    let c = Query.call Γ key p a want d
    in Reads (specialized c) (reduced c) (Application.reduced (build {p} plan) a (want , d))
  readback p ⦃ plan ⦄ key a want d =
    accurate (compile {start} {λ _ → vacant} plan none none refl) tt (assemble (signature p) a want d)
      _ (output-type (signature p) a want d)
