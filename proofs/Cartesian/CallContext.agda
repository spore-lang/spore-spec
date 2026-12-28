{-# OPTIONS --safe --without-K --two-level #-}

-- Open interpretation of an arbitrary number of locals. The table
-- is a variable in ordinary kernel syntax. Its keys are the actual
-- type, local and proof codes, even when many slots share a type.
module Cartesian.CallContext where

open import Cartesian.CallReplay
open import Cartesian.CallDefinitions using (module Compile; module Shape)
open Shape public using (Builds; type-param; value-param; id-param; list-body; var-body; skip)
open import Cartesian.Decision using (decided; and?)
open import Kernel.Spine using (parameter; indexed)
open import Agda.Primitive using (SSet; SSetω)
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

opaque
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
  unfolding T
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

  opaque
    unfolding T
    reads-type : ∀ u → M.interpret (T u) env ≡ X u
    reads-type u = refl

  decode : ∀ u → M.interpret (T u) env → X u
  decode u = cast (reads-type u)

  decode-proof : ∀ u {x} → x ≡ x → decode u x ≡ decode u x
  decode-proof u = along (reads-type u)
    where
      along : ∀ {A B : Set} (e : A ≡ B) {x : A} → x ≡ x → cast e x ≡ cast e x
      along refl p = p

  observed : ∀ u → Code → Row (X u)
  observed u x = decode u (M.sound (value u x) env) , λ q → decode-proof u (M.sound (proof u x q) env)

  opaque
    unfolding T reads-type value proof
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
    open R public using (env; reads-type; decode; decode-proof)

    private
      reads : ∀ u x h → R.observed u x ≡ valid u x h
      reads u x h = trans (R.reads-row u x) (lookup-value u x h (at-slot u x))

    reads-value : ∀ u x h → decode u (M.sound (value u x) env) ≡ local-value u x h
    reads-value u x h = cong fst (reads u x h)

    reads-proof : ∀ u x h q e →
      subst (λ z → z ≡ z) (reads-value u x h) (decode-proof u (M.sound (proof u x q) env)) ≡
      local-proof u x h q e
    reads-proof u x h q e =
      trans (along {u} (reads u x h) q) (lookup-proof u x h q e (evidence u x q))

    returns-value : ∀ u x h {t} → K._≃_ t (value u x) → decode u (M.sound t env) ≡ local-value u x h
    returns-value u x h step = trans (cong (λ f → decode u (f env)) (M.computation step)) (reads-value u x h)

    returns-proof : ∀ u x h q e {t} → K._≃_ t (proof u x q) →
      subst (λ z → z ≡ z) (reads-value u x h) (decode-proof u (M.sound t env)) ≡ local-proof u x h q e
    returns-proof u x h q e step = trans (cong (λ f →
      subst (λ z → z ≡ z) (reads-value u x h) (decode-proof u (f env))) (M.computation step))
      (reads-proof u x h q e)

module ForContext (Γ : List Code) = Compile T value proof Γ

-- The symbolic readback and the open kernel use different syntax.
-- Each constructor matches the classifier and the very same key
-- (or empty constructor). No propositional equality of values is used.
data Reflects (t : Code) (v : Choice Value) : {A : K.Ty Δ lzero} → K.Tm Δ A → SSetω where
  empty-at : ∀ {u} → list ∙ u ≡ t → hit (nil u) ≡ v → Reflects t v (K.nil {A = T u})
  value-at : ∀ {u x} → u ≡ t → hit (named x) ≡ v → Reflects t v (value u x)
  proof-at : ∀ {u x q} → id-type ∙ u ∙ x ∙ x ≡ t → hit (named q) ≡ v → Reflects t v (proof u x q)

private
  reflect : ∀ Γ {t v A} {x : K.Tm Δ A} → ForContext.Reads Γ t v x → Reflects t v x
  reflect Γ (ForContext.as-list _ e p) = empty-at e p
  reflect Γ (ForContext.as-local (ForContext.is-type _) _ e p) = value-at e p
  reflect Γ (ForContext.as-local (ForContext.is-id _ _) _ e p) = proof-at e p

-- Only the binder shape is resolved by instance search. Generate both
-- the open implementation and its readback theorem from that same plan.
record Elaborated (p : Program) : SSet where
  constructor compiled
  field
    plan : Builds p

  schema : ∀ Γ → Realization Γ p
  schema Γ = ForContext.build Γ plan

  -- Trace.aligned identifies the ordered sequence of observations.
  -- Each solution, including every row in that sequence, carries the
  -- kernel reduction and its exact correspondence with source readback.
  record Exact {Γ key a o} (h : Trace Γ key p a o) : SSetω where
    constructor agree
    open Trace h public
    module Applied (s : Solution Γ p a) = Application (schema Γ) a s
    field
      checked : ∀ s → let c = reported Γ key p a s in
        Reflects (specialized c) (reduced c) (Applied.reduced s)

  exact : ∀ {Γ key a o} (h : Trace Γ key p a o) → Exact h
  exact {Γ} {key} {a} h = agree
    (λ s → reflect Γ (ForContext.readback Γ p ⦃ plan ⦄ key a (fst s) (snd s)))

elaborate : ∀ p → ⦃ _ : Builds p ⦄ → Elaborated p
elaborate p ⦃ d ⦄ = compiled d

instance
  from-declaration : ∀ {Γ p} → ⦃ d : Builds p ⦄ → Realization Γ p
  from-declaration {Γ} {p} ⦃ d ⦄ = Elaborated.schema (elaborate p ⦃ d ⦄) Γ
