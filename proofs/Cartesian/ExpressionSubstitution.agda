{-# OPTIONS --safe --without-K --two-level #-}

-- Substitute an entire checked caller for a telescope of formals.
-- The same map acts on types, values and proof positions. In
-- particular a formal type can become a compound Id or List.
module Cartesian.ExpressionSubstitution where

open import Cartesian.Expression
open import Cartesian.ExpressionKernel using (Frame; module InFrame)
import Inference.Conversion as C
open import Cartesian.ExpressionReplay using (module Common)
open import Cartesian.ExpressionCore using (Ordinal; Layout; Stack; module Reconstruct)
open import Cartesian.CallDefinitions using (module Shape; module Compile)
import Inference.Decoration as D
import Kernel.Spine as S
import Syntax as K

names : (ℕ → Code) → ℕ → Code
names ρ (suc (suc (suc (suc (suc i))))) = ρ i
names ρ i = ref i

act : (ℕ → Code) → Code → Code
act ρ = C.map-code (names ρ)

Binds : List Code → List Code → (ℕ → Code) → Set
Binds Γ Δ ρ = ∀ i {t} → hit t ≡ lookup i Γ → hit (act ρ t) ≡ types Δ (ρ i)

module Change {Γ Δ ρ} (well : Binds Γ Δ ρ) where
  private
    σ = act ρ
    module L = Small Γ
    module R = Small Δ

  -- Classification commutes with all well-typed substitutions,
  -- including those identifying distinct variables.
  classify-at : ∀ x {t} → hit t ≡ types Γ x → hit (σ t) ≡ types Δ (σ x)
  classify-at x = read x (head Γ x) refl
    where
      atom-at : ∀ i {t} → hit t ≡ infer Γ (ref i) → hit (σ t) ≡ types Δ (σ (ref i))
      atom-at 0 ()
      atom-at 1 h = cong (hit ∘ σ) (inj h)
      atom-at 2 h = cong (hit ∘ σ) (inj h)
      atom-at 3 ()
      atom-at 4 ()
      atom-at (suc (suc (suc (suc (suc i))))) h = well i h

      form : ∀ u → Structure u → L.ValidType u → R.ValidType (σ u)
      form _ (basic i) h = atom-at i h
      form _ (list-shape {u} _) h =
        R.list-type (σ u) (classify-at u (L.element-type u h))
      form _ (id-shape {u} _ x y) h =
        let a , b = L.endpoints u x y h
            p = classify-at u (fst a)
        in R.id-type-of (σ u) (σ x) (σ y) (p , classify-at x (snd a)) (p , classify-at y (snd b))

      read : ∀ x {s t} → Head Γ x s → types Γ x ≡ s → hit t ≡ s → hit (σ t) ≡ types Δ (σ x)
      read _ (plain {i}) _ p = atom-at i p
      read x (small-at label make) e p with label p
      ... | refl = form x (make p) (trans p (sym e))
      read _ (list-value u _ no-items) e p with classifier-of (list ∙ u) (types Γ u) (trans p (sym e))
      ... | refl , h = snd (R.nil-value (σ u) (classify-at u h))
      read _ (list-value u _ (more-items x xs)) e p with L.item-type u x xs (trans p (sym e))
      ... | refl =
        let h , k = L.elements u u x xs (trans p (sym e))
            a = classify-at u (fst h)
        in snd (R.item-value (σ u) (σ x) (σ xs) (a , classify-at x (snd h))
          (R.list-type (σ u) a , classify-at xs (snd k)))
      read _ (refl-at u x _) e p with L.self-type u x (trans p (sym e))
      ... | refl , h =
        let a , b = fst (L.endpoints u x x h)
        in snd (R.refl-value (σ u) (σ x) (classify-at u a , classify-at x b))
      read _ invalid-at _ ()

  transform : ∀ u x → IsValue (types Γ) u x → IsValue (types Δ) (σ u) (σ x)
  transform u x (h , k) = classify-at u h , classify-at x k

  -- The caller's interpretation now interprets every open occurrence
  -- in the original declaration. There is no new semantic assumption.
  pull : ∀ {g} {Ω : K.Ctx g} → Frame Δ Ω → Frame Γ Ω
  Frame.T (pull f) u h = Frame.T f (σ u) (classify-at u h)
  Frame.read (pull f) u x h = Frame.read f (σ u) (σ x) (transform u x h)
  Frame.lists (pull f) u h = Frame.lists f (σ u) (classify-at u h)
  Frame.empty-list (pull f) u h = Frame.empty-list f (σ u) (classify-at u h)
  Frame.list-item (pull f) u x xs h k =
    Frame.list-item f (σ u) (σ x) (σ xs) (transform u x h) (transform (list ∙ u) xs k)
  Frame.ids (pull f) u x y h k = Frame.ids f (σ u) (σ x) (σ y) (transform u x h) (transform u y k)
  Frame.identity (pull f) u x h = Frame.identity f (σ u) (σ x) (transform u x h)

-- Each input is a typed subtree. The ordinary variables follow the
-- implicit ones, in the same order in which the body was checked.
at-slot : ℕ → Choice Code → Code
at-slot i (hit x) = x
at-slot i miss = local i

actual : Call → ℕ → Code
actual c i = at-slot i (lookup i (inputs c ++ operands c))

record Instance (Γ Δ : List Code) (c : Call) (v : Checked (types Γ)) (z : Code) : Set where
  constructor instance-of
  σ = act (actual c)
  field
    assigned : Binds Γ Δ (actual c)
    present : ∀ i {t} → hit t ≡ lookup i Γ → lookup i (inputs c ++ operands c) ≡ hit (actual c i)
    classifier-at-call : σ (ty v) ≡ specialized c
    result-at-call : σ (value v) ≡ z

  open Change {Γ} {Δ} {actual c} assigned public

  regular : Context.Typed [] Γ → Small.ValidType Δ (specialized c) → Small.ValidType Γ (ty v)
  regular ok h with Small.regular Γ ok (value v) (sym (classified v))
  ... | inr supported = supported
  ... | inl eq = abort (impossible (trans h (cong (types Δ) (trans
      (sym classifier-at-call) (cong σ eq)))))
    where
      impossible : hit type ≡ types Δ type → ⊥
      impossible ()

  module InCaller {g} {Ω : K.Ctx g} (f : Frame Δ Ω)
      {p t ts} (e : Entry (types Δ) c p t ts)
      (checked-args : D.Every {Entry (types Δ)} ts) (layout : Stack ts) where
    private
      module R = InFrame f
      module L = InFrame (pull f)
      open Frame f
      open Compile ν T val prf using (index-of)
      open Ordinal

      -- Convert only the strict index, never the equality proof.
      address : ∀ {i} → Ordinal i → Shape.Address
      address first-node = Shape.here
      address (next-node ⦃ i ⦄) = Shape.up (address i)

      index : ∀ {i} (j : Ordinal i) → index-of (address j) ≡ i
      index first-node = refl
      index (next-node ⦃ i ⦄) = cong suc (index i)

      -- The position proof selects the actual subtree. Searching for
      -- the first argument with the desired value would be unsound.
      entry-at : ∀ {i x u} (j : Ordinal i) → local i ≡ x → hit u ≡ types Γ x → R.Replacement (σ x)
      entry-at {i} {x} j eq h = Reconstruct.stack-at f layout checked-args [] (Reconstruct.nils f)
        (address j) (trans (Entry.slots e (index-of (address j)))
          (trans (cong (λ n → lookup n (inputs c ++ operands c)) (index j))
            (trans (present i (trans h (cong (types Γ) (sym eq)))) (cong (hit ∘ σ) eq))))

      -- A proof may also have been passed to an ordinary type
      -- parameter. Its classifier at this site fixes the presentation.
      local-expansion : ∀ {i} → Ordinal i → L.Render (local i)
      L.as-type (local-expansion j {x} eq) h =
        R.as-type (entry-at j eq h) (classify-at x h)
      L.as-term (local-expansion j {x} eq) (L.is-type {u} a) h =
        R.as-term (entry-at j eq h) (R.is-type (classify-at u a)) (classify-at x h)
      L.as-term (local-expansion j {x} eq) (L.is-id {u} {a} {b} l r) h =
        R.as-term (entry-at j eq h) (R.is-id (transform u a l) (transform u b r)) (classify-at x h)

      pattern step j = next-node ⦃ j ⦄
      atom-at : ∀ {i} → Ordinal i → L.Render (ref i)
      atom-at (step (step (step (step (step j))))) = local-expansion j
      atom-at _ _ = L.replace-by (λ _ → S.fixed-type) (λ _ _ → S.fixed)

      module OpenBody = Reconstruct.With (pull f) atom-at

    -- Plug every actual expansion before contracting the open body.
    -- This is the very same recursion as for a top-level caller.
    expand : ∀ {r} → Layout r → r ≡ raw v → Small.ValidType Γ (ty v) → R.Render z
    expand l agrees h eq =
      let tree = subst (All (types Γ)) (sym agrees) (D.proof (expression v))
          open-term = OpenBody.render-core l tree (trans (cong C.normal agrees) (normalizes v))
          evidence = h , sym (classified v)
      in R.from-value (transform (ty v) (value v) evidence)
        (L.as-term open-term (L.is-type h) (snd evidence)) (trans result-at-call eq)

-- Compare an application with its instantiated source tree in the
-- same kernel context. Both sides contain the original subexpressions.
module Unfold {Γ Δ c p t ts} {v : Checked (types Γ)}
    (ok : Context.Typed [] Γ) (d : All (types Δ) (delta c p t ts))
    (instantiated : Instance Γ Δ c v (Entry.result-value (fst d)))
    {r : Tree} (exact : r ≡ raw v) {g} {Ω : K.Ctx g} (f : Frame Δ Ω)
    ⦃ site : Layout (delta c p t ts) ⦄ ⦃ body : Layout r ⦄ where
  open InFrame f
  private
    e = fst d
    arguments : ∀ {k q u xs} → Layout (delta k q u xs) → Stack xs
    arguments (Layout.call-at ⦃ _ ⦄ ⦃ _ ⦄ ⦃ xs ⦄) = xs

    module B = Instance.InCaller instantiated f e (snd (snd d)) (arguments site)

    -- Keep the expansions abstract at the use site. Conversion only
    -- needs their common index and their contraction proofs.
    opaque
      actual-tree : Replacement (Entry.result-value e)
      actual-tree = Reconstruct.render-core f site d (Entry.computes e)

      body-tree : Small.ValidType Δ (specialized c) → Replacement (Entry.result-value e)
      body-tree h = B.expand body exact (Instance.regular instantiated ok h) refl

  module AtType {k} (a : Domain k (specialized c)) where
    private
      specialized-body = body-tree (small-domain a)
      at-call = sym (Entry.classified e)
    open Common (as-term actual-tree a at-call) (as-term specialized-body a at-call)
      public using (same; commutes) renaming (left-term to application; right-term to unfolded)
