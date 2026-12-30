{-# OPTIONS --safe --without-K --two-level #-}

-- Interpret finite caller contexts. Value entries are indexed by the
-- exact source variable and proof entries by its two ordered endpoints
-- and proof variable. There are no values or proofs outside these slots.
module Cartesian.CallLocals where

open import Cartesian.CallReplay
open import Cartesian.Decision using (decided; Decide)
open import Arithmetic.Natural using (_<_; bottom; rise)
import Syntax as K
import Model as M
open K using (_▻_; _[_]; _⟨_⟩; wk; top; Π; Id; U; payload; extend; drop-block; block; slot)

-- Only evidence for decidable code lookups is unique. Nothing here
-- asserts that two inhabitants of Id in the interpretation coincide.
unique : ∀ {ν u x} (h k : IsValue ν u x) → h ≡ k
unique (a , b) (c , d) = cong₂ _,_ (decided (choice codes) a c) (decided (choice codes) b d)

private
  ordinal : Code → ℕ
  ordinal (ref (suc (suc (suc (suc (suc i)))))) = i
  ordinal _ = 0

  inside : ∀ (Γ : List Code) i {t} → hit t ≡ lookup i Γ → i < length Γ
  inside [] _ ()
  inside (_ ∷ _) zero _ = rise bottom
  inside (_ ∷ ts) (suc i) e = rise (inside ts i e)

  -- The three primitive small types have classifier Type. A value or
  -- proof with a different classifier must be a bound local.
  located : ∀ Γ t x → ¬ (t ≡ type) → hit t ≡ infer Γ x →
    (local (ordinal x) ≡ x) × (ordinal x < length Γ)
  located Γ t x neq h with origin Γ x | h
  ... | bound-at i | e = refl , inside Γ i e
  ... | small | e = abort (neq (inj e))
  ... | unknown | ()

  not-type : ∀ Γ u → hit type ≡ infer Γ u → ¬ (u ≡ type)
  not-type Γ .type () refl

  -- This variable supplies only the interpretation of small types.
  -- In particular, it does not supply an inhabitant of each type.
  Base = K.ε ▻ Π (payload Code) (U lzero)
  initial : Code → K.Ty Base lzero
  initial u =
    let a = K.cast (K.rev (K.sub-payload wk)) (K.literal u)
    in K.El (K.cast (K.chain (K.extend-at wk a) (K.sub-U (extend wk a)))
      (K.app (K.cast (K.sub-Π wk) top) a))

module Keys (ν : Types) where
  record Point : Set where
    constructor point
    field
      u x : Code
      h : IsValue ν u x

  record Edge : Set where
    constructor edge
    field
      u x y : Code
      h : IsValue ν u x
      k : IsValue ν u y
      q : Code
      e : IsProof ν u x y q

  point-equal : ∀ p r → Point.x p ≡ Point.x r → p ≡ r
  point-equal (point u x h) (point v .x k) refl with inj (trans (snd h) (sym (snd k)))
  ... | refl = cong (point u x) (unique {ν} {u} {x} h k)

  edge-equal : ∀ p r → Edge.q p ≡ Edge.q r → p ≡ r
  edge-equal (edge u x y h k q e) (edge v a b l m .q f) refl with
    cong (fst ∘ parts) (inj (trans e (sym f))) |
    cong (fst ∘ (snd ∘ parts)) (inj (trans e (sym f))) |
    cong (snd ∘ (snd ∘ parts)) (inj (trans e (sym f)))
  ... | refl | refl | refl with unique {ν} {u} {x} h l | unique {ν} {u} {y} k m
  ...   | refl | refl = cong (edge u x y h k q) (decided (choice codes) e f)

  point? : Decide Point
  point? p r with codes (Point.x p) (Point.x r)
  ... | yes eq = yes (point-equal p r eq)
  ... | no bad = no (bad ∘ cong Point.x)

module Caller (Γ : List Code) where
  private
    open Keys (infer Γ)
    point-code : ∀ p → (local (ordinal (Point.x p)) ≡ Point.x p) × (ordinal (Point.x p) < length Γ)
    point-code (point u x (h , k)) = located Γ u x (not-type Γ u h) k

    edge-code : ∀ p → (local (ordinal (Edge.q p)) ≡ Edge.q p) × (ordinal (Edge.q p) < length Γ)
    edge-code (edge u x y h k q e) = located Γ (id-type ∙ u ∙ x ∙ y) q (λ ()) e

    positions : ∀ {X : Set} (name : X → Code) →
      (∀ p → (local (ordinal (name p)) ≡ name p) × (ordinal (name p) < length Γ)) →
      (∀ p r → name p ≡ name r → p ≡ r) → K.Positions X
    positions name valid same = K.positions (length Γ) (ordinal ∘ name) (λ x → snd (valid x))
      λ {p} {r} e → same p r (trans (sym (fst (valid p))) (trans (cong local e) (fst (valid r))))

  -- The concrete List[Int] interpretation uses these same source
  -- positions with the kernel's integer type at every value slot.
  points = positions Point.x point-code point-equal

  private
    edges = positions Edge.q edge-code edge-equal

    Values = block Base points (λ p → initial (Point.u p))
    at-value : ∀ u x → Slot Γ u x → K.Tm Values (initial u [ drop-block ])
    at-value u x h = slot (point u x h)

    endpoints : Edge → K.Ty Values lzero
    endpoints (edge u x y h k _ _) = Id (at-value u x h) (at-value u y k)

  opaque
    Δ : K.Ctx (lsuc lzero)
    Δ = block Values edges endpoints

    T : Code → K.Ty Δ lzero
    T u = initial u [ drop-block ] [ drop-block ]

    value : ∀ u x → Slot Γ u x → K.Tm Δ (T u)
    value u x h = at-value u x h ⟨ drop-block ⟩

    proof : ∀ u x y (h : Slot Γ u x) (k : Slot Γ u y) q → About Γ u x y q →
      K.Tm Δ (Id (value u x h) (value u y k))
    proof u x y h k q e = K.cast (K.sub-Id drop-block) (slot (edge u x y h k q e))

  record Assignment (X : Code → Set) : Set where
    field
      local-value : ∀ u x → Slot Γ u x → X u
      local-proof : ∀ u x y h k q → About Γ u x y q → local-value u x h ≡ local-value u y k

  module Reading {X} (a : Assignment X) where
    open Assignment a
    opaque
      unfolding Δ T value proof
      env : M.Env Δ
      env = ((tt , X) , λ { (point u x h) → local-value u x h }) ,
        λ { (edge u x y h k q e) → local-proof u x y h k q e }

      reads-type : ∀ u → M.interpret (T u) env ≡ X u
      reads-type u = refl

    decode : ∀ u → M.interpret (T u) env → X u
    decode u = cast (reads-type u)

    opaque
      unfolding Δ T value proof env reads-type
      reads-value : ∀ u x h → decode u (M.sound (value u x h) env) ≡ local-value u x h
      reads-value u x h = refl

      decode-proof : ∀ u x y h k → M.interpret (Id (value u x h) (value u y k)) env →
        local-value u x h ≡ local-value u y k
      decode-proof u x y h k z = z

      reads-proof : ∀ u x y h k q e →
        decode-proof u x y h k (M.sound (proof u x y h k q e) env) ≡ local-proof u x y h k q e
      reads-proof u x y h k q e = refl

    at-env : ∀ {A : K.Ty Δ lzero} {t z : K.Tm Δ A} → K._≃_ t z → M.sound t env ≡ M.sound z env
    at-env {A} step = cong (λ (f : (ρ : M.Env Δ) → M.interpret A ρ) → f env) (M.computation step)

    returns-value : ∀ u x h {t} → K._≃_ t (value u x h) → decode u (M.sound t env) ≡ local-value u x h
    returns-value u x h step = trans (cong (decode u) (at-env step)) (reads-value u x h)

    returns-proof : ∀ u x y h k q e {t} → K._≃_ t (proof u x y h k q e) →
      decode-proof u x y h k (M.sound t env) ≡ local-proof u x y h k q e
    returns-proof u x y h k q e step = trans (cong (decode-proof u x y h k) (at-env step))
      (reads-proof u x y h k q e)

  -- Recover an assignment from any kernel environment, including
  -- those obtained by an arbitrary substitution into the caller.
  module FromEnv (ρ : M.Env Δ) where
    opaque
      unfolding Δ Reading.env
      X : Code → Set
      X = snd (fst (fst ρ))

      assignment : Assignment X
      Assignment.local-value assignment u x h = snd (fst ρ) (point u x h)
      Assignment.local-proof assignment u x y h k q e = snd ρ (edge u x y h k q e)

      roundtrip : ρ ≡ Reading.env assignment
      roundtrip = refl

  -- An arbitrary simultaneous substitution, built in dependency order.
  -- Each equality is supplied only after its two endpoints have been
  -- reindexed by the same substitution into the value context.
  module Instantiate {g} {Ω : K.Ctx g} (σ : K.Sub Ω Base)
      (v : ∀ u x → Slot Γ u x → K.Tm Ω (initial u [ σ ]))
      (p : ∀ u x y h k q → About Γ u x y q → K.Tm Ω (Id (v u x h) (v u y k))) where
    private
      arguments-at : ∀ a → K.Tm Ω (initial (Point.u a) [ σ ])
      arguments-at a = v (Point.u a) (Point.x a) (Point.h a)

      θ : K.Sub Ω Values
      θ = K.supply σ arguments-at

      specializes : ∀ u x y h k q e →
        K._≈_ (endpoints (edge u x y h k q e) [ θ ]) (Id (v u x h) (v u y k))
      specializes u x y h k q e =
        K.chain (K.sub-Id θ) (K.chain (K.Id-cast (K.supply-drop {slots = points} σ arguments-at (initial u)))
          (K.Id-cong (K.sub-slot σ arguments-at (point u x h)) (K.sub-slot σ arguments-at (point u y k))))

      witnesses : ∀ a → K.Tm Ω (endpoints a [ θ ])
      witnesses (edge u x y h k q e) = K.cast (K.rev (specializes u x y h k q e)) (p u x y h k q e)

    opaque
      unfolding Δ
      substitution : K.Sub Ω Δ
      substitution = K.supply θ witnesses

    module Evaluate (γ : M.Env Ω) where
      X : Code → Set
      X u = M.interpret (initial u [ σ ]) γ

      assignment : Assignment X
      Assignment.local-value assignment u x h = M.sound (v u x h) γ
      Assignment.local-proof assignment u x y h k q e = M.sound (p u x y h k q e) γ

      opaque
        unfolding substitution Reading.env
        commutes : M.substitute substitution γ ≡ Reading.env assignment
        commutes = refl
