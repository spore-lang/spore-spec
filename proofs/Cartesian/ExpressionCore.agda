{-# OPTIONS --safe --without-K --two-level #-}

-- Realize the actual elaborated tree, including applications copied
-- into omitted arguments. The strict layout supplies no terms, hints
-- or typing information. All those come from the replay certificate.
module Cartesian.ExpressionCore where

open import Cartesian.Expression
open import Cartesian.ExpressionKernel using (Frame; module InFrame)
open import Cartesian.CallDefinitions using (module Shape; module Compile)
open import Agda.Primitive using (SSet; SSetω)
open import Evidence.Decision using (nat?)
open import Inference.Telescope nat? using (reverse-onto)
import Cartesian.ExpressionTrace as T
import Inference.Conversion as C
import Inference.Comparison as B
import Inference.Decoration as D
import Kernel.Spine as S
import Syntax as K

-- A position used to select kernel syntax must itself be strict.
-- Its only information is the ordinal, independently of the term.
data Ordinal : ℕ → SSet where
  instance
    first-node : Ordinal zero
    next-node : ∀ {i} → ⦃ _ : Ordinal i ⦄ → Ordinal (suc i)

-- The same finite shape search as in CallContext, applied to the
-- declaration recovered at each node. Structural recursion on these
-- strict layouts never eliminates a fibrant equality into kernel syntax.
data Ternary : ℕ → SSet where
  instance
    list-item : Ternary 3
    identity-type : Ternary 4

mutual
  data Layout : Tree → SSet where
    instance
      leaf : ∀ {n} → ⦃ _ : Ordinal n ⦄ → Layout (name n)
      list-at : ∀ {a} → ⦃ _ : Layout a ⦄ → Layout (name 3 · a)
      nil-at : ∀ {a} → ⦃ _ : Layout a ⦄ → Layout (name 0 · (name 3 · a))
      refl-form : ∀ {a x} → ⦃ _ : Layout a ⦄ → ⦃ _ : Layout x ⦄ → Layout (name 4 · a · x)
      triple : ∀ {n a x y} → ⦃ _ : Ternary n ⦄ → ⦃ _ : Layout a ⦄ → ⦃ _ : Layout x ⦄ →
        ⦃ _ : Layout y ⦄ → Layout (name n · a · x · y)
      call-at : ∀ {c p t xs} → ⦃ _ : Shape.Builds p ⦄ →
        ⦃ _ : Layout t ⦄ → ⦃ _ : Stack xs ⦄ → Layout (delta c p t xs)

  data Stack : List Tree → SSet where
    instance
      done : Stack []
      push : ∀ {x xs} → ⦃ _ : Layout x ⦄ → ⦃ _ : Stack xs ⦄ → Stack (x ∷ xs)

-- Group arguments as the implementation compares them. Nominal Id
-- has three siblings. A list record has a tag and independent fields.
-- For refl the implicit carrier belongs to the instantiated head.
module Comparison where
  open Layout
  open Stack
  open B using (Plan; _◇_; child)

  tag : ∀ {t} → Plan t → Plan (name 3 · t)
  tag a = B.atom 3 ◇ child a

  triple-plan : ∀ {n a x y} → Ternary n → Plan a → Plan x → Plan y → Plan (name n · a · x · y)
  triple-plan Ternary.identity-type a x y = B.atom 4 ◇ child a ◇ child x ◇ child y
  triple-plan Ternary.list-item a x xs = child (tag a) ◇ child x ◇ child xs

  mutual
    measure : ∀ {x} → Layout x → Plan x
    measure (leaf {n}) = B.atom n
    measure (list-at ⦃ a ⦄) = tag (measure a)
    measure (nil-at ⦃ a ⦄) = B.atom 0 ◇ child (tag (measure a))
    measure (refl-form ⦃ a ⦄ ⦃ x ⦄) = child (B.atom 4 ◇ child (measure a)) ◇ child (measure x)
    measure (triple ⦃ k ⦄ ⦃ a ⦄ ⦃ x ⦄ ⦃ y ⦄) = triple-plan k (measure a) (measure x) (measure y)
    measure (call-at {c} {p} ⦃ _ ⦄ ⦃ t ⦄ ⦃ xs ⦄) = B.call c p (measure t) (arguments xs)

    arguments : ∀ {xs} → Stack xs → B.Stack xs
    arguments done = B.done
    arguments (push ⦃ x ⦄ ⦃ xs ⦄) = B.push (measure x) (arguments xs)

private
  absurd : {A : SSetω} → ⊥ → A
  absurd ()

  none : ∀ i {x} → C.select i [] ≡ hit x → ⊥
  none _ ()

module Reconstruct {Γ g} {Δ : K.Ctx g} (frame : Frame Γ Δ) where
  open Frame frame
  open InFrame frame
  open Compile ν T val prf using (index-of; Replacements)
  open Shape using (Address; here; up)

  -- Accumulate raw children in declaration order. The supplied proof
  -- at each index is for that very argument, even for duplicates.
  Expansions : List Tree → SSetω
  Expansions ys = ∀ i {v} → C.select (index-of i) ys ≡ hit v → Replacement v

  nils : Expansions []
  nils i eq = absurd (none (index-of i) eq)

  assemble : ∀ {n u x y} → Ternary n → Replacement u → Replacement x → Replacement y →
    Render (ref n ∙ u ∙ x ∙ y)
  assemble Ternary.list-item = literal-item
  assemble Ternary.identity-type = id-form-at

  -- Keep the body traversal identical when instantiating it with
  -- unreduced actual arguments instead of neutral local variables.
  module With (expand-name : ∀ {i} → Ordinal i → Render (ref i)) where
    -- The type and value children follow the very same recursion. Its
    -- result contains the formation or the term expansion required at
    -- that occurrence, before the binder's dependent cast.
    mutual
      render-core : ∀ {t} → Layout t → All ν t → ∀ {z} → C.normal t ≡ hit z → Replacement z
      render-core (leaf ⦃ i ⦄) _ p = expand-name i (inj p)
      render-core (list-at {a} ⦃ l ⦄) (_ , d) p =
        let u , h = T.total a d
            eq = inj (trans (sym (cong (hit list ⊛_) h)) p)
        in list-form (render-core l d h) eq
      render-core (nil-at {a} ⦃ l ⦄) (_ , _ , d) p =
        let u , h = T.total a d
            eq = inj (trans (sym (cong (hit type ⊛_) (cong (hit list ⊛_) h))) p)
        in literal-list (render-core l d h) eq
      render-core (refl-form {a} {x} ⦃ l ⦄ ⦃ b ⦄) ((_ , d) , s) p =
        let u , h = T.total a d
            v , e = T.total x s
            eq = inj (trans (sym (cong₂ _⊛_ (cong (hit id-type ⊛_) h) e)) p)
        in literal-refl (render-core l d h) (render-core b s e) eq
      render-core (triple {n} {a} {x} {y} ⦃ kind ⦄ ⦃ l ⦄ ⦃ b ⦄ ⦃ c ⦄) (((_ , d) , s) , t) p =
        let u , h = T.total a d
            v , e = T.total x s
            w , f = T.total y t
            eq = inj (trans (sym (cong₂ _⊛_ (cong₂ _⊛_ (cong (hit (ref n) ⊛_) h) e) f)) p)
        in assemble kind (render-core l d h) (render-core b s e) (render-core c t f) eq
      render-core (call-at {c} {b} {t} {xs} ⦃ plan ⦄ ⦃ _ ⦄ ⦃ stack ⦄) (e , _ , ds) p =
        let open Entry e renaming (slots to ordered)
            rs = stack-at stack ds [] nils
            at-arg : Replacements (fst derivation ++ actuals args₀)
            at-arg i h = rs i (trans (ordered (index-of i))
              (trans (cong (λ q → lookup (index-of i) (inputs q ++ operands q)) (sym agrees)) h))
            result-ok = trans (cong reduced agrees) readback
        in combine (callee c) src ⦃ plan ⦄ args₀ want derivation at-arg result-ok
          (inj (trans (sym computes) p))

      stack-at : ∀ {xs} → Stack xs → D.Every {Entry ν} xs → ∀ ys → Expansions ys → Expansions (reverse-onto xs ys)
      stack-at done _ ys rs = rs
      stack-at (push {x} ⦃ h ⦄ ⦃ hs ⦄) (d , ds) ys rs =
        stack-at hs ds (x ∷ ys) λ where
          here → render-core h d
          (up i) → rs i

  open With (λ _ _ → replace-by (λ _ → S.fixed-type) (λ _ _ → S.fixed)) public

  -- A source derivation by itself also supplies a complete tree.
  -- Layout is inferred from that tree, just as for a checked image.
  opaque
    render : ∀ (v : Checked ν) → ⦃ _ : Layout (raw v) ⦄ → Render (value v)
    render v ⦃ l ⦄ eq = render-core l (D.proof (expression v))
      (trans (normalizes v) (cong hit eq))

  module AtTerm (v : Checked ν) ⦃ l : Layout (raw v) ⦄ = Rendered v (render v ⦃ l ⦄)

  roots : ∀ {xs} → Stack xs → D.Every {Entry ν} xs → Expansions xs
  roots done _ = nils
  roots (push ⦃ p ⦄ ⦃ ps ⦄) (h , hs) here = render-core p h
  roots (push ⦃ p ⦄ ⦃ ps ⦄) (h , hs) (up i) = roots ps hs i

-- The checked roots belong to the original caller and carry enough
-- structure to rebuild the actual input at any of their positions.
record Complete (Γ : List Code) (xs : List Tree) : SSet where
  constructor complete
  field
    context : Context.Typed [] Γ
    traced : T.Trace (types Γ) xs
    layout : Stack xs

  module InContext {g} {Δ : K.Ctx g} (frame : Frame Γ Δ) where
    open Frame frame
    open InFrame frame
    open Reconstruct frame using (roots)
    open Compile ν T val prf using (index-of)

    -- Keep a witnessed expansion abstract when instantiating the
    -- semantic theorem. Its type and contraction stay available.
    opaque
      at-root : ∀ i (v : Checked ν) → lookup (index-of i) xs ≡ hit (raw v) → Render (value v)
      at-root i v h eq = roots layout (T.Trace.every traced) i
        (trans (C.selected (index-of i) xs h) (trans (normalizes v) (cong hit eq)))

    -- Recover a nested application, including all of its own children.
    -- The path can pass through a dependent result or an inserted slot.
    module AtCall (i : ℕ) {x c p t ys} (h : lookup i xs ≡ hit x)
        (path : Occurs (delta c p t ys) x) ⦃ l : Layout (delta c p t ys) ⦄ where
      private
        v = checked-call {ν} {c} {p} {t} {ys} (T.descend path (T.Trace.root traced i h))
      open Reconstruct.AtTerm frame v ⦃ l ⦄ public

    module AtRoot (i : Shape.Address) (v : Checked ν) (h : lookup (index-of i) xs ≡ hit (raw v)) =
      Rendered v (at-root i v h)

checked-layout : ∀ {Γ xs} → T.Trace (types Γ) xs → ⦃ _ : Stack xs ⦄ →
  Context.Typed [] Γ → Complete Γ xs
checked-layout p ⦃ layout ⦄ valid = complete valid p layout
