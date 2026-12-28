{-# OPTIONS --safe --without-K --two-level #-}

-- Open interpretation of an arbitrary number of locals. The table
-- is a variable in ordinary kernel syntax. Its keys are the actual
-- type, local and proof codes, even when many slots share a type.
module Cartesian.CallContext where

open import Cartesian.CallReplay
open import Cartesian.CallDefinitions
open import Cartesian.Decision using (decided; and?)
open import Kernel.Spine using (parameter; indexed)
open import Agda.Primitive using (SSetω)
import Syntax as K
import Model as M
open K using (_▻_; _[_]; _≈_; wk; top; Π; Id; U; payload; extend; extend-wk; chain)
  renaming (Σ to Pair; cast to coerce)

private
  variable
    d g i j : Level
    Ω : K.Ctx d
    Ξ : K.Ctx g
    A : K.Ty Ξ i
    B : K.Ty (Ξ ▻ A) j

  Key : K.Ty Ξ lzero
  Key = payload Code

  address : (σ : K.Sub Ω Ξ) → Code → K.Tm Ω (Key [ σ ])
  address σ x = coerce (K.rev (K.sub-payload σ)) (K.literal x)

  fetch : ∀ {F : K.Ty (Ξ ▻ Key) j} (σ : K.Sub Ω Ξ) →
    K.Tm Ω (Π Key F [ σ ]) → (x : Code) → K.Tm Ω (F [ extend σ (address σ x) ])
  fetch σ f x = coerce (K.extend-at σ (address σ x))
    (K.app (coerce (K.sub-Π σ) f) (address σ x))

  left : (σ : K.Sub Ω Ξ) → K.Tm Ω (Pair A B [ σ ]) → K.Tm Ω (A [ σ ])
  left σ p = K.fst (coerce (K.sub-Σ σ) p)

  right : (σ : K.Sub Ω Ξ) → (p : K.Tm Ω (Pair A B [ σ ])) →
    K.Tm Ω (B [ extend σ (left σ p) ])
  right σ p = coerce (K.extend-at σ (left σ p)) (K.snd (coerce (K.sub-Σ σ) p))

  -- (u : Code) → Σ (A : Type) ((x : Code) → Σ (a : A) ((q : Code) → Id a a))
  Table : K.Ty K.ε (lsuc lzero)
  Table = Π Key (Pair (U lzero) (Π Key (Pair (parameter [ wk ]) (Π Key (Id top top [ wk ])))))

Δ = K.ε ▻ Table

private
  σ : ∀ u → K.Sub Δ (K.ε ▻ Key)
  σ u = extend wk (address wk u)

  θ : ∀ u → K.Sub Δ (K.ε ▻ Key ▻ U lzero)
  θ u = extend (σ u) (left (σ u) (fetch wk top u))

T : Code → K.Ty Δ lzero
T u = parameter [ θ u ]

private
  ρ : ∀ u x → K.Sub Δ (K.ε ▻ Key ▻ U lzero ▻ Key)
  ρ u x = extend (θ u) (address (θ u) x)

  row = λ u x → fetch (θ u) (right (σ u) (fetch wk top u)) x
  raw = λ u x → left (ρ u x) (row u x)
  domain = λ u x → extend-wk (θ u) (address (θ u) x) parameter

-- Keep the projections folded when comparing calls at the same key.
opaque
  value : ∀ u → Code → K.Tm Δ (T u)
  value u x = coerce (domain u x) (raw u x)

  proof : ∀ u x → Code → K.Tm Δ (Id (value u x) (value u x))
  proof u x q =
    let τ = extend (ρ u x) (raw u x) in
    coerce (chain (extend-wk τ (address τ q) (Id top top))
      (chain (indexed (ρ u x) (raw u x)) (K.Id-cast (domain u x))))
      (fetch τ (right (ρ u x) (row u x)) q)

-- The three lookups reduce at their actual keys. Keep a value paired
-- with all of its proof variables so the subsequent transport uses
-- exactly the equality obtained by reading that value.
Row : Set → Set
Row X = Σ X λ z → Code → z ≡ z

module Reading (X : Code → Set) (xs : ∀ u → Code → Row (X u)) where
  env : M.Env Δ
  env = tt , λ u → X u , xs u

  reads-type : ∀ u → M.interpret (T u) env ≡ X u
  reads-type u = refl

  observed : ∀ u → Code → Row (X u)
  observed u x = M.sound (value u x) env , λ q → M.sound (proof u x q) env

  opaque
    unfolding value proof
    reads-row : ∀ u x → observed u x ≡ xs u x
    reads-row u x = refl

-- The kernel table is total, while a source context has only finitely
-- many well-typed entries. Extend any assignment on those entries and
-- recover it at the very same keys. Defaults are used only off-domain.
module Locals (Γ : List Code) (X : Code → Set) where
  private
    single : ∀ {a b} (p q : a ≡ b) → p ≡ q
    single = decided (choice codes)

  Slot : Code → Code → Set
  Slot u x = (hit type ≡ infer Γ u) × (hit u ≡ infer Γ x)

  About : Code → Code → Code → Set
  About u x q = hit (id-type ∙ u ∙ x ∙ x) ≡ infer Γ q

  record Assignment : Set where
    field
      local-value : ∀ u x → Slot u x → X u
      local-proof : ∀ u x h q → About u x q → local-value u x h ≡ local-value u x h

  module Extend (a : Assignment) (other : ∀ u → X u) where
    open Assignment a
    private
      select : ∀ u x h q → Dec (About u x q) → local-value u x h ≡ local-value u x h
      select u x h q (yes e) = local-proof u x h q e
      select u x h q (no _) = refl

      check = choice codes
      evidence = λ u x q → check (hit (id-type ∙ u ∙ x ∙ x)) (infer Γ q)
      at-slot = λ u x → and? (check (hit type) (infer Γ u)) (check (hit u) (infer Γ x))

      valid : ∀ u x → Slot u x → Row (X u)
      valid u x h = local-value u x h , λ q → select u x h q (evidence u x q)

      entry : ∀ u x → Dec (Slot u x) → Row (X u)
      entry u x (yes h) = valid u x h
      entry u x (no _) = other u , λ _ → refl

      lookup-value : ∀ u x h d → entry u x d ≡ valid u x h
      lookup-value u x h (yes k) = cong (valid u x)
        (cong₂ _,_ (single (fst k) (fst h)) (single (snd k) (snd h)))
      lookup-value u x h (no bad) = abort (bad h)

      lookup-proof : ∀ u x h q e d → select u x h q d ≡ local-proof u x h q e
      lookup-proof u x h q e (yes f) = cong (local-proof u x h q) (single f e)
      lookup-proof u x h q e (no bad) = abort (bad e)

      along : ∀ {u} {r s : Row (X u)} (p : r ≡ s) q →
        subst (λ z → z ≡ z) (cong fst p) (snd r q) ≡ snd s q
      along refl q = refl

    private module R = Reading X (λ u x → entry u x (at-slot u x))
    open R public using (env; reads-type)

    private
      reads : ∀ u x h → R.observed u x ≡ valid u x h
      reads u x h = trans (R.reads-row u x) (lookup-value u x h (at-slot u x))

    reads-value : ∀ u x h → M.sound (value u x) env ≡ local-value u x h
    reads-value u x h = cong fst (reads u x h)

    reads-proof : ∀ u x h q e →
      subst (λ z → z ≡ z) (reads-value u x h) (M.sound (proof u x q) env) ≡ local-proof u x h q e
    reads-proof u x h q e =
      trans (along {u} (reads u x h) q) (lookup-proof u x h q e (evidence u x q))

module ForContext (Γ : List Code) where
  module E = Empty (infer Γ) T
  module D = Definitions (infer Γ) T (λ u _ x _ → value u x) (λ u _ x _ q _ → proof u x q)
  module B = D.Build T

instance
  from-empty : ∀ {Γ} → Realization Γ empty-list
  from-empty {Γ} = realize (ForContext.E.decode Γ) (ForContext.E.schema Γ)

  from-pick : ∀ {Γ} → Realization Γ pick
  from-pick {Γ} = realize (λ t → M.interpret (T t)) (ForContext.D.Pick.schema Γ)

  from-build : ∀ {Γ} → Realization Γ build
  from-build {Γ} = realize (ForContext.B.decode Γ) (ForContext.B.schema Γ)

  from-recall : ∀ {Γ} → Realization Γ recall
  from-recall {Γ} = realize (λ t → M.interpret (T t)) (ForContext.D.Recall.schema Γ)

  from-forward : ∀ {Γ} → Realization Γ forward
  from-forward {Γ} = realize (ForContext.D.Forward.decode Γ) (ForContext.D.Forward.schema Γ)

-- The symbolic readback and the open kernel use different syntax.
-- An instance must match both the classifier and the very same key
-- (or empty constructor). No propositional equality of values is used.
data Reflects : Code → Choice Value → {A : K.Ty Δ lzero} → K.Tm Δ A → SSetω where
  instance
    empty-at : ∀ {u} → Reflects (list ∙ u) (hit (nil u)) (K.nil {A = T u})
    value-at : ∀ {u x} → Reflects u (hit (named x)) (value u x)
    proof-at : ∀ {u x q} → Reflects (id-type ∙ u ∙ x ∙ x) (hit (named q)) (proof u x q)

module Match (r : Results Δ) where
  open Results r
  data All : List D → List Call → SSetω where
    instance
      none : All [] []
      more : ∀ {d ds c cs} →
        ⦃ _ : Reflects (specialized c) (reduced c) (normal d) ⦄ →
        ⦃ _ : All ds cs ⦄ → All (d ∷ ds) (c ∷ cs)

  private
    calls : Observation → List Call
    calls (returned c _) = c ∷ []
    calls (assertion c _ _) = c ∷ []
    calls (boundary _ _ _ rows) = map snd rows

  Exact : Observation → SSetω
  Exact o = All entries (calls o)

  exact : ∀ o → ⦃ p : Exact o ⦄ → Exact o
  exact o ⦃ p ⦄ = p
