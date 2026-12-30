{-# OPTIONS --safe --without-K --two-level #-}

-- Linear evidence for all pairwise conversion decisions in a caller.
-- Positions include discarded children, types and inferred arguments.
-- Neither a partial constructor spine nor the tag of [] is an operand.
module Cartesian.ExpressionAudit where

open import Cartesian.ExpressionReplay
open import Cartesian.ExpressionCore using (Complete; Layout; Stack)
open import Cartesian.ExpressionCore public using (Ordinal)
open Layout
open Ordinal
open Stack
open import Agda.Primitive using (SSet; SSetω)
import Cartesian.ExpressionTrace as T
import Cartesian.ExpressionDefinition as Def
import Cartesian.ExpressionCore as Core
open import Cartesian.ExpressionKernel using (Frame; module InFrame)
import Syntax as K
import Inference.Decoration as D
import Inference.Conversion as C
import Inference.Comparison as B
import Inference.Resolved as U
open import Arithmetic.Natural using (_≤_; ≤-trans; ≤-refl; rise)

-- The observer has one distinguished universe entry and no way to
-- report an undefined normal form or an unclassified ordinary term.
data Label : Set where
  item : Code → Code → Label
  universe : Label

private
  code : Label → Code
  code (item _ v) = v
  code universe = type

  class : Label → Choice Code
  class (item t _) = hit t
  class universe = miss

  expected : Label → Choice Code × Choice Code
  expected s = hit (code s) , class s

  variable
    ν : Types
    t : Tree
    ts : List Tree

  Node : Types → Set
  Node ν = Σ Tree λ x → All ν x × B.Plan x

  module Bounds {ν} (cost : Node ν → ℕ) where
    depth : List (Node ν) → ℕ
    depth [] = 0
    depth (n ∷ ns) = B.maximum (cost n) (depth ns)

    below : (ns : List (Node ν)) → ∀ i {n} → lookup i ns ≡ hit n → cost n ≤ depth ns
    below [] _ ()
    below (x ∷ xs) zero e = subst (λ n → cost n ≤ depth (x ∷ xs)) (inj e)
      (fst (B.lower (cost x) (depth xs)))
    below (x ∷ xs) (suc i) e = ≤-trans (below xs i e) (snd (B.lower (cost x) (depth xs)))

  total : (n : Node ν) → Σ Code λ v → C.normal (fst n) ≡ hit v
  total (t , h , _) = T.total t h

  work : Node ν → ℕ
  work n = U.work (fst n) (snd (total n))

  classify : Types → Choice Code → Choice Code
  classify _ miss = miss
  classify ν (hit v) = ν v

  actual : Node ν → Choice Code × Choice Code
  actual {ν} (t , _) = C.normal t , classify ν (C.normal t)

  -- Traverse the layout once. In addition to the occurrence sequence
  -- retain a kernel expansion for each position, for any interpretation
  -- of the caller. Selecting a position never needs a new layout search.
  record Table (Γ : List Code) : SSetω where
    constructor tabulate
    field
      nodes : List (Node (types Γ))
      render : ∀ {g} {Δ : K.Ctx g} (f : Frame Γ Δ) {i} → Ordinal i → ∀ {n} → lookup i nodes ≡ hit n →
        ∀ {v} → C.normal (fst n) ≡ hit v → InFrame.Replacement f v
  open Table

  variable
    δ : List Code

  empty-table : Table δ
  nodes empty-table = []
  render empty-table _ _ ()

  insert : Layout t → All (types δ) t → Table δ → Table δ
  nodes (insert {t = t} l p acc) = (t , p , Core.Comparison.measure l) ∷ nodes acc
  render (insert l p acc) f first-node h e =
    Core.Reconstruct.render-core f l p (trans (cong (C.normal ∘ fst) (inj h)) e)
  render (insert l p acc) f (next-node ⦃ k ⦄) h e = render acc f k h e

  -- Postorder, with the original declaration order in an argument
  -- group. A delta's stack is stored in reverse order. Use the same
  -- strict layout as reconstruction to visit only whole expressions.
  mutual
    visit : Layout t → All (types δ) t → Table δ → Table δ
    visit a@leaf p acc = insert a p acc
    visit a@(list-at ⦃ l ⦄) p acc = visit l (snd p) (insert a p acc)
    visit a@(nil-at ⦃ l ⦄) p acc = visit l (snd (snd p)) (insert a p acc)
    visit a@(refl-form ⦃ l ⦄ ⦃ x ⦄) p acc =
      visit l (snd (fst p)) (visit x (snd p) (insert a p acc))
    visit a@(triple ⦃ _ ⦄ ⦃ l ⦄ ⦃ x ⦄ ⦃ y ⦄) p acc =
      visit l (snd (fst (fst p))) (visit x (snd (fst p)) (visit y (snd p) (insert a p acc)))
    visit a@(call-at ⦃ _ ⦄ ⦃ l ⦄ ⦃ xs ⦄) p acc =
      arguments xs (snd (snd p)) (visit l (fst (snd p)) (insert a p acc))

    arguments : Stack ts → D.Every {Entry (types δ)} ts → Table δ → Table δ
    arguments done _ acc = acc
    arguments (push ⦃ l ⦄ ⦃ ls ⦄) p acc = arguments ls (snd p) (visit l (fst p) acc)

  forest : Stack ts → D.Every {Entry (types δ)} ts → Table δ → Table δ
  forest done _ acc = acc
  forest (push ⦃ l ⦄ ⦃ ls ⦄) p acc = visit l (fst p) (forest ls (snd p) acc)

  locate : ∀ (xs : List (Node ν)) ys → map actual xs ≡ map expected ys →
    ∀ i {s} → lookup i ys ≡ hit s →
      Σ (Node ν) λ n → (lookup i xs ≡ hit n) × (actual n ≡ expected s)
  locate _ [] _ _ ()
  locate [] (_ ∷ _) ()
  locate (x ∷ xs) (y ∷ ys) h zero e =
    x , refl , trans (inj (cong (lookup 0) h)) (cong expected (inj e))
  locate (_ ∷ xs) (_ ∷ ys) h (suc i) e = locate xs ys (cong tail h) i e

record Audit {env A O read terms claim obs} (h : Conclusion env {A} {O} read terms claim obs)
    (parameters : List Tree) (reported : List Label) : SSet where
  constructor audit
  private
    Γ = Scope.context env
    ν₀ = types Γ
    vs = Scope.annotations env
    image = Conclusion.compiled h

  field
    ⦃ shape ⦄ : Stack parameters
    checked-parameters : SameImage id (D.terms vs) parameters

  matches : D.terms vs ≡ parameters
  matches = cong snd checked-parameters

  -- Parameter expressions remain available as independently typed
  -- roots, including annotations of locals unused in the body.
  signature-image : Complete Γ parameters
  signature-image = Core.complete (Complete.context image)
    (T.trace (subst (D.Every {Entry ν₀}) matches (D.all-terms vs))) shape

  private
    scan : ∀ {ts} → Complete Γ ts → Table Γ → Table Γ
    scan c = forest (Complete.layout c) (T.Trace.every (Complete.traced c))
    table = scan image (scan signature-image empty-table)
    entries = nodes table

  field
    agrees : map actual entries ≡ map expected reported

  -- Bound all comparisons by one pass over the positions. Comparing
  -- unlike types is still a separate failing check, even with fuel.
  private
    module Fixed = Bounds {ν₀} (λ n → B.depth (snd (snd n)))
    module Structural = Bounds {ν₀} work
    longest = Structural.depth entries

  required = Fixed.depth entries

  -- Each operand may require unfolding on the same path. An arbitrary
  -- number of already present fields adds nothing to either allowance.
  allowance = suc longest

  within : ∀ n → B.maximum allowance n ≡ n → allowance ≤ n
  within n e = subst (allowance ≤_) e (fst (B.lower allowance n))

  fits : ∀ n → B.maximum required n ≡ n → required ≤ n
  fits n e = subst (required ≤_) e (fst (B.lower required n))

  -- Retrieve the expression at the observed ordinal even when other
  -- positions have the same normal form. This includes Type itself.
  module Position (i : ℕ) {s} (pos : lookup i reported ≡ hit s) where
    private
      found = locate entries reported agrees i pos
      eq = snd (snd found)
    n = fst found
    position = fst (snd found)
    plan = snd (snd n)
    limit : B.depth plan ≤ required
    limit = Fixed.below entries i position
    expansions : work n ≤ longest
    expansions = Structural.below entries i position

    computes : C.normal (fst n) ≡ hit (code s)
    computes = cong fst eq
    has-type : ν₀ (code s) ≡ class s
    has-type = trans (sym (cong (classify ν₀) computes)) (cong snd eq)

  -- The table covers every complete subexpression, so this also
  -- connects calls copied into inferred arguments, result types or
  -- unused parameters to their own open, checked definitions.
  -- Project the addresses before looking up the declarations. This
  -- keeps the proof-bearing terms out of the library traversal.
  private
    addresses = map (Def.address ∘ fst) entries

  module Links (lib : Def.Library)
      (consistent : map (Def.actual ∘ fst) entries ≡ map (Def.Link.declared lib) addresses) where
    private
      module L = Def.Link lib
      identify : ∀ (xs : List (Node ν₀)) i {n} → lookup i xs ≡ hit n →
        map (Def.actual ∘ fst) xs ≡ map L.declared (map (Def.address ∘ fst) xs) →
        Def.actual (fst n) ≡ L.expected (fst n)
      identify [] _ () _
      identify (x ∷ _) zero h q = subst (λ z → Def.actual (fst z) ≡ L.expected (fst z))
        (inj h) (inj (cong (lookup 0) q))
      identify (_ ∷ xs) (suc i) h q = identify xs i h (cong tail q)

    unfold-at : ∀ i {s} (pos : lookup i reported ≡ hit s) → L.Resolution Γ (fst (Position.n i pos))
    unfold-at i pos = let open Position i pos in
      L.interpret {Γ} (fst n) (fst (snd n)) (identify entries i position consistent)

  module Any (i j : ℕ) {s t} (p : lookup i reported ≡ hit s)
      (q : lookup j reported ≡ hit t) =
    C.Compare {fst (Position.n i p)} {fst (Position.n j q)} (Position.computes i p) (Position.computes j q)

  module Guarded (i j : ℕ) {s t} (p : lookup i reported ≡ hit s)
      (q : lookup j reported ≡ hit t) where
    private
      module X = Position i p
      module Y = Position j q
    open U.Compare {fst X.n} {fst Y.n} (snd (total X.n)) (snd (total Y.n)) public renaming (bound to budget)

    covers : ∀ n → allowance ≤ n → enough n n
    covers n h = inl (≤-trans (rise X.expansions) h)

    sufficient : ∀ n → allowance ≤ n → Dec (C._≈_ (fst X.n) (fst Y.n))
    sufficient n h = U.decided (covers n h) (check n)

  module Limited (i j : ℕ) {s t} (p : lookup i reported ≡ hit s)
      (q : lookup j reported ≡ hit t) where
    private
      module X = Position i p
      module Y = Position j q
    equal = B.equal X.plan Y.plan
    open B.Compare X.plan Y.plan X.computes Y.computes public renaming (bound to budget)

    covers : ∀ n → required ≤ n → C._≈_ (fst X.n) (fst Y.n) → equal n ≡ true
    covers n h = sufficient n (≤-trans X.limit h) (≤-trans Y.limit h)

  -- A value or a small type has an ordinary typing judgement, with
  -- its classifier presented here in normal form.
  module AtIndex (i : ℕ) {t v} (pos : lookup i reported ≡ hit (item t v)) where
    open Position i pos
    term : Checked ν₀
    term = checked t v (D.literal t) (D.view (fst n) computes (fst (snd n))) has-type

    regular : (t ≡ type) ⊎ Small.ValidType Γ t
    regular = Small.regular Γ (Complete.context image) v (sym has-type)

    opaque
      at-position : ∀ {g} {Δ : K.Ctx g} (frame : Frame Γ Δ) → Ordinal i → InFrame.Render frame v
      at-position f k eq = render table f k position (trans computes (cong hit eq))

    module Kernel {g} {Δ : K.Ctx g} (frame : Frame Γ Δ) ⦃ k : Ordinal i ⦄ =
      InFrame.Rendered frame term (at-position frame k)

  -- Any pair in the entire table, even across distinct roots.
  module Between (i j : ℕ) {t v u w} (p : lookup i reported ≡ hit (item t v))
      (q : lookup j reported ≡ hit (item u w)) where
    left = AtIndex.term i p
    right = AtIndex.term j q
    open Conversion left right public

    accepts : (t ≡ u) × (v ≡ w) → Converts
    accepts = sound

    rejects : ¬ ((t ≡ u) × (v ≡ w)) → ¬ Converts
    rejects neq = neq ∘ complete

    module Depth = Limited i j p q
    module Steps = Guarded i j p q

    -- The returned evidence is the input of Kernel below, for those
    -- very positions and including both classifier conversions.
    private
      Test = U.Answer (C._≈_ (raw left) (raw right))

    from-positive : ∀ {P} (a : Test P) → t ≡ u → U.outcome a ≡ U.equal → Converts
    from-positive a eq h = Class.complete eq , U.accept a h

    different : ∀ {P} (a : Test P) → U.outcome a ≡ U.distinct → ¬ Converts
    different a h = U.reject a h ∘ snd

    verified : ∀ n → t ≡ u → U.outcome (Steps.check n) ≡ U.equal → Converts
    verified n = from-positive (Steps.check n)

    direct : ∀ k n → t ≡ u → U.outcome (Steps.direct k n) ≡ U.equal → Converts
    direct k n = from-positive (Steps.direct k n)

    -- A successful retry recovers the typed conversion, hence the
    -- same kernel theorem as an ordinary positive comparison.
    retry : ∀ n m → t ≡ u → Depth.equal n ≡ false → Depth.equal m ≡ true →
      Converts × (¬ (Depth.budget ≤ n))
    retry n m classes h k = (Class.complete classes , e) , too-small
      where
        e = Depth.sound m k
        impossible : false ≡ true → ⊥
        impossible ()
        too-small : ¬ (Depth.budget ≤ n)
        too-small z = impossible (trans (sym h) (Depth.eventually n z e))

    module Kernel {g} {Δ : K.Ctx g} (frame : Frame Γ Δ) (both : Converts)
        ⦃ a : Ordinal i ⦄ ⦃ b : Ordinal j ⦄ =
      Together frame left right (AtIndex.at-position i p frame a) (AtIndex.at-position j q frame b) both
