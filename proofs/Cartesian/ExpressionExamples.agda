{-# OPTIONS --safe --without-K --two-level #-}

-- Small independent examples of the tree interface. The implementation
-- observer supplies larger instances from parsed and elaborated Spore.
module Cartesian.ExpressionExamples where

open import Cartesian.ExpressionFaces
import Cartesian.ExpressionAudit as Audit
import Cartesian.ExpressionDefinition as Def
import Cartesian.CallContext as Call
import Cartesian.ExpressionCore as Core
import Cartesian.ExpressionKernel as Kernel
import Cartesian.ExpressionModel as Model
import Cartesian.ExpressionTrace as Trace
import Cartesian.ExpressionSubstitution as Sub
import Inference.Conversion as C
import Inference.Structural as S
import Syntax as K
import Model as M

private
  x y q r : Code
  x = local 0
  y = local 1
  q = local 2
  r = local 3
  xy = id-type ∙ int ∙ x ∙ y
  Γ = int ∷ int ∷ xy ∷ xy ∷ []
  ok = Context.admit Γ tt

  keep = program (fn (rigid type ∷ []) (meta 0 ∷ []) (meta 0)) (use 0)
  proof = rigid id-type ∗ meta 0 ∗ prior 0 ∗ prior 1
  hold = program (fn (rigid type ∷ []) (meta 0 ∷ meta 0 ∷ proof ∷ []) proof) (use 0)
  finish = program (fn (rigid type ∷ meta 0 ∷ meta 0 ∷ [])
    ((rigid id-type ∗ meta 0 ∗ meta 1 ∗ meta 2) ∷ []) (meta 0)) (use 1)

  kept : Code → Expr
  kept v = apply 0 (Call.elaborate keep) omitted (give (atom v) end)
  held : Code → Expr
  held p = apply 1 (Call.elaborate hold) omitted (give (kept x) (give (kept y) (give (atom p) end)))
  last = apply 2 (Call.elaborate finish) omitted (give (held q) end)

  -- Independently specify the entire raw stack. The outer call must
  -- receive keep(y) and keep(x), not just their normal forms.
  k : Code → Tree
  k v = delta (invoke 0 (int ∷ []) (v ∷ []) (type ∷ int ∷ []) int (hit v)) keep
    (name 1) (C.embed v ∷ name 1 ∷ [])
  classifier₀ = name 4 · name 1 · k x · k y
  p : Code → Tree
  p v = delta (invoke 1 (int ∷ []) (x ∷ y ∷ v ∷ []) (type ∷ int ∷ int ∷ xy ∷ []) xy (hit v))
    hold classifier₀ (C.embed v ∷ k y ∷ k x ∷ name 1 ∷ [])
  pass : Code → Expr
  pass v = apply 0 (Call.elaborate keep) omitted (give (held v) end)
  forwarding : Code → Tree
  forwarding v = delta (invoke 0 (xy ∷ []) (v ∷ []) (type ∷ xy ∷ []) xy (hit v)) keep
    classifier₀ (p v ∷ classifier₀ ∷ [])
  result₀ = delta (invoke 2 (int ∷ x ∷ y ∷ []) (q ∷ []) (type ∷ int ∷ int ∷ xy ∷ []) int (hit y))
    finish (name 1) (p q ∷ k y ∷ k x ∷ name 1 ∷ [])

-- Both the element carrier and the values are left open in the
-- semantic check below. The tail and the empty constructor each
-- retain their own type argument.
private
  values = collection (give (kept x) (give (kept y) end))
  list-int = name 3 · name 1
  raw-items = list-int · k x · (list-int · k y · (name 0 · list-int))

module Items = Direct (canonical Γ) values (annotated (list-of (atom int))) using (certificate; module Kernel)
items = Items.certificate {o = Γ , returns-tree (hit list-int) list-int raw-items} refl ok

module Nested = Direct (canonical Γ) last (annotated (atom int)) using (certificate; module Kernel)
nested = Nested.certificate {o = Γ , returns-tree (hit (name 1)) (name 1) result₀} refl ok

module Proof = Direct (canonical Γ) (held r) (annotated (indexed (atom int) (atom x) (atom y))) using (certificate; module Kernel)
returned-proof = Proof.certificate {o = Γ , returns-tree (hit (C.embed xy)) classifier₀ (p r)} refl ok

-- The same proof is an ordinary value at a polymorphic occurrence
-- of keep. The carrier is itself an identity at both applications.
module Generic = Direct (canonical Γ) (pass r) unannotated using (certificate; module Kernel)
generic = Generic.certificate {o = Γ , returns-tree miss classifier₀ (forwarding r)} refl ok

private
  lhs = indexed (atom int) (kept x) (kept y)
  rhs = indexed (atom int) (atom x) (atom y)

module Computed = Direct (canonical Γ) lhs unannotated using (certificate; module Kernel)
computed = Computed.certificate {o = Γ , returns-tree miss (name 0) classifier₀} refl ok

module TypeEquality = Compare (canonical Γ) lhs rhs (indexed (atom int) (atom x) (kept y)) using (certificate; module Kernel)
type-equality = TypeEquality.certificate {o = Γ ,
  proves (name 0) classifier₀ (C.embed xy) (name 0) (name 4 · name 1 · C.embed x · k y)} refl ok

-- The local proof carries two unreduced indices. The inferred
-- operands of finish come from the parameter declaration itself.
module ParametersOf where
  open Audit using (item)
  ps = bind (atom int) (bind (atom int) (bind lhs done))
  unfinished = bind (atom int) (bind lhs (bind (atom int) done))
  no-forward-reference : ¬ Header.Proof unfinished
  no-forward-reference = Header.impossible unfinished refl

  caller = Header.caller ps tt
  take = apply 2 (Call.elaborate finish) omitted (give (atom q) end)
  obtained = delta (invoke 2 (int ∷ x ∷ y ∷ []) (q ∷ []) (type ∷ int ∷ int ∷ xy ∷ []) int (hit y))
    finish (name 1) (C.embed q ∷ k y ∷ k x ∷ name 1 ∷ [])
  module Use = Direct caller take unannotated using (certificate; locals)
  usage = Use.certificate {o = (int ∷ int ∷ xy ∷ []) , returns-tree miss (name 1) obtained} refl (Use.locals tt)

  int-type = item type int
  positions : Code → List Audit.Label
  positions v = int-type ∷ item int v ∷ int-type ∷ item int v ∷ []
  entries = (int-type ∷ []) ++ positions x ++ positions y ++
    (item xy q ∷ int-type ∷ item int y ∷ int-type ∷ []) ++
    (int-type ∷ int-type ∷ int-type ∷ []) ++ positions x ++ positions y ++ item type xy ∷ []
  table = Audit.audit {h = usage} {parameters = name 1 ∷ name 1 ∷ classifier₀ ∷ []}
    {reported = entries} refl refl

  -- Compare a term in the body with a different occurrence in the
  -- parameter list. The second pair has the same type but differs.
  module Same = Audit.Audit.Between table 8 23 refl refl
  module Apart = Audit.Audit.Between table 4 11 refl refl
  same : Same.Converts
  same = Same.accepts (refl , refl)
  apart : ¬ Apart.Converts
  apart = Apart.rejects (λ { (_ , ()) })

  -- At depth zero keep(x) and x are different syntax. A negative
  -- answer there cannot refute conversion. The pair above remains
  -- genuinely distinct even after both heads have been exposed.
  module Reducible = Audit.Audit.Between table 4 2 refl refl
  recovered = Reducible.retry 0 1 refl refl refl

  -- Both schedules recover the same typed proposition. An early
  -- stop of the structural schedule rules out only its coverage.
  stopped : ¬ Reducible.Steps.enough 0 0
  stopped = S.short (Reducible.Steps.check 0) refl
  accepted : Reducible.Converts
  accepted = Reducible.verified 1 refl refl
  rejected : ¬ Apart.Converts
  rejected = Apart.different (Apart.Steps.check 1) refl
  live : Reducible.Converts
  live = Reducible.direct 2 1 refl refl
  live-negative : ¬ Apart.Converts
  live-negative = Apart.different (Apart.Steps.direct 3 1) refl
  partial-head = S.short (Apart.Steps.direct 2 1) refl
  live-stop = S.short (Reducible.Steps.direct 1 1) refl
  total-comparison = Reducible.Steps.decide
  covered = Reducible.Steps.sufficient 48 (Audit.Audit.within table 48 refl)

  identical : Same.Depth.equal 0 ≡ true
  identical = refl

  unequal : Apart.Depth.equal 48 ≡ false
  unequal = refl

-- Either of these proof positions can be used to type the very same
-- outer call. They must not become interchangeable by conversion.
module Different = Pair (canonical Γ) (held q) (held r) using (certificate)
different = Different.certificate
  {o = Γ , comparison classifier₀ (p q) classifier₀ (p r) false} refl ok

separate : ¬ (C._≈_ (p q) (p r))
separate h = Conclusion.meaning different (C.same , h)

-- A substitution of open expressions may make a negative answer
-- positive. Replace slot 3 by an unreduced call returning slot 2.
module Identify where
  open import Evidence.Decision using (nat?)
  σ : ℕ → Tree
  σ i with nat? i 8
  ... | yes _ = forwarding q
  ... | no _ = name i
  ρ : ℕ → Code
  ρ i with nat? i 8
  ... | yes _ = q
  ... | no _ = ref i

  substitution : ∀ i → C.normal (σ i) ≡ hit (ρ i)
  substitution i with nat? i 8
  ... | yes _ = refl
  ... | no _ = refl

  module Changed = C.Substitute σ refl
  module Again = Changed.Total.After ρ substitution {x = p q} {y = p r} {a = q} {b = r} refl refl
  identified : C._≈_ (Changed.act (p q)) (Changed.act (p r))
  identified = Again.complete refl

module Positive = Pair (canonical Γ) last (kept y) using (certificate; module Kernel)
positive = Positive.certificate {o = Γ , comparison (name 1) result₀ (name 1) (k y) true} refl ok

module Right = Compare (canonical Γ) last (kept y) (atom y) using (certificate; module Kernel)
right = Right.certificate {o = Γ , proves (name 1) result₀ (k y) (name 1) (C.embed y)} refl ok

module Wrong = Compare (canonical Γ) last (kept y) (atom x) using (impossible)
wrong-argument = Wrong.impossible refl

-- Slot 1 of finish is an inferred index. Reuse the same lookup under
-- hold, where that occurrence was written explicitly.
module Positions = Trace.Trace (Core.Complete.traced (Conclusion.compiled nested))
inferred = Positions.at-call 0 refl (Trace.slotᵀ 1 refl Trace.hereᵀ)
explicit = Positions.at-call 0 refl (Trace.slotᵀ 0 refl (Trace.slotᵀ 1 refl Trace.hereᵀ))

agreement : C._≈_ (k y) (C.embed y)
agreement = Entry.converts inferred

-- The exported function itself has a nested body. Its head instruction
-- agrees with keep, but unfolding retrieves both applications. The
-- caller passes another application in place of the formal.
module Compose where
  A z : Code
  A = local 0
  z = local 1
  twice = apply 0 (Call.elaborate keep) omitted (give (kept z) end)
  module Decl = Def.Source (signature keep) twice (atom A)
  module BodyOf = Decl.CheckedBody tt tt
  module Export = BodyOf.Export refl (λ _ → refl) tt

  instruction : Export.compiled ≡ keep
  instruction = refl

  module Use = Direct (canonical Γ)
    (apply 3 (Call.elaborate Export.compiled) omitted (give (kept y) end)) unannotated using (certificate)

  call-type = invoke 3 (int ∷ []) (y ∷ []) (type ∷ int ∷ []) int (hit y)
  use-twice = delta call-type keep (name 1) (k y ∷ name 1 ∷ [])
  obs = Use.certificate {o = Γ , returns-tree miss (name 1) use-twice} refl ok
  module PositionsOf = Trace.Trace (Core.Complete.traced (Conclusion.compiled obs))
  complete-tree : All (types Γ) use-twice
  complete-tree = PositionsOf.root 0 refl
  module Occurrence = Export.AtCall (fst complete-tree)

  -- Each step still has its declaration's observation. Only the
  -- operands and classifier are acted on by this substitution.
  step : Tree → Tree → Tree
  step t arg = delta (invoke 0 (A ∷ []) (z ∷ []) (type ∷ A ∷ []) A (hit z))
    keep t (arg ∷ t ∷ [])

  original = step (C.embed A) (step (C.embed A) (C.embed z))
  original-check : original ≡ raw BodyOf.term
  original-check = refl

  nested-argument : Occurrence.unfolded ≡ step (name 1) (step (name 1) (k y))
  nested-argument = refl

  substitution = Export.instantiate {Γ} (fst complete-tree) (snd (snd complete-tree))
  module InCaller = Sub.Unfold BodyOf.locals-ok complete-tree substitution original-check

  normalized : C.normal Occurrence.unfolded ≡ hit y
  normalized = Occurrence.evaluated

  beta : C._≈_ use-twice Occurrence.unfolded
  beta = Occurrence.expands

  -- A proof term can only be classified when its operand has
  -- the claimed type, even when classifying a normal code directly.
  wrong-carrier : types Γ (self bool y) ≡ miss
  wrong-carrier = refl

-- Base carriers and all four caller slots remain arbitrary. The
-- results below are equalities in those carriers after *any* kernel
-- substitution. They include the actual proof at slot 3.
module Open (X : Code → Set) where
  module O = Model.Open Γ ok X
  open Kernel.InFrame O.frame using (is-type; is-id)
  module L = Items.Kernel.AtType O.frame items (is-type refl) using (application; after)
  module Replaced = Compose.InCaller.AtType O.frame (is-type refl)
  module Y = Nested.Kernel.AtType O.frame nested (is-type refl) using (application; after)
  module R = Proof.Kernel.AtType O.frame returned-proof (is-id (refl , refl) (refl , refl)) using (application; after)
  module G = Generic.Kernel.AtNormal.AtType O.frame generic xy r refl refl (is-type refl) using (application; after)
  module U = Computed.Kernel.AsType O.frame computed refl using (formation; after)
  module Sites = Core.Complete.InContext (Conclusion.compiled nested) O.frame using (module AtCall)
  module Inserted = Sites.AtCall 0 refl (Trace.slotᵀ 1 refl Trace.hereᵀ) using (module AtType)
  module Hidden = Inserted.AtType (is-type refl) using (application; after)
  module Types = TypeEquality.Kernel.AsType O.frame type-equality refl using (proof; left-term; right-term)
  module Both = Positive.Kernel.Positive.AtType O.frame positive refl (is-type refl) using (commutes)
  module E = Right.Kernel.AtType O.frame right (is-type refl) using (proof; left-term; right-term)

  list-after : ∀ {g} {Ω : K.Ctx g} (σ : K.Sub Ω O.Δ) (γ : M.Env Ω) →
    M.sound (K._⟨_⟩ L.application σ) γ ≡
      Call.Caller.Assignment.local-value (snd (M.substitute σ γ)) int x (refl , refl) ∷
      Call.Caller.Assignment.local-value (snd (M.substitute σ γ)) int y (refl , refl) ∷ []
  list-after = L.after

  unfolds-after : ∀ {g} {Ω : K.Ctx g} (σ : K.Sub Ω O.Δ) (γ : M.Env Ω) →
    M.sound (K._⟨_⟩ Replaced.application σ) γ ≡ M.sound (K._⟨_⟩ Replaced.unfolded σ) γ
  unfolds-after = Replaced.commutes

  value-after : ∀ {g} {Ω : K.Ctx g} (σ : K.Sub Ω O.Δ) (γ : M.Env Ω) →
    M.sound (K._⟨_⟩ Y.application σ) γ ≡ Call.Caller.Assignment.local-value (snd (M.substitute σ γ)) int y (refl , refl)
  value-after = Y.after

  hidden-after : ∀ {g} {Ω : K.Ctx g} (σ : K.Sub Ω O.Δ) (γ : M.Env Ω) →
    M.sound (K._⟨_⟩ Hidden.application σ) γ ≡
      Call.Caller.Assignment.local-value (snd (M.substitute σ γ)) int y (refl , refl)
  hidden-after = Hidden.after

  proof-after : ∀ {g} {Ω : K.Ctx g} (σ : K.Sub Ω O.Δ) (γ : M.Env Ω) →
    M.sound (K._⟨_⟩ R.application σ) γ ≡
      Call.Caller.Assignment.local-proof (snd (M.substitute σ γ)) int x y (refl , refl) (refl , refl) r refl
  proof-after = R.after

  generic-after : ∀ {g} {Ω : K.Ctx g} (σ : K.Sub Ω O.Δ) (γ : M.Env Ω) →
    M.sound (K._⟨_⟩ G.application σ) γ ≡
      Call.Caller.Assignment.local-proof (snd (M.substitute σ γ)) int x y (refl , refl) (refl , refl) r refl
  generic-after = G.after

  type-after : ∀ {g} {Ω : K.Ctx g} (σ : K.Sub Ω O.Δ) (γ : M.Env Ω) →
    M.interpret (K._[_] U.formation σ) γ ≡
      (Call.Caller.Assignment.local-value (snd (M.substitute σ γ)) int x (refl , refl) ≡
       Call.Caller.Assignment.local-value (snd (M.substitute σ γ)) int y (refl , refl))
  type-after = U.after

  type-witness : K.Tm O.Δ (K.Id Types.left-term Types.right-term)
  type-witness = Types.proof

  witness : K.Tm O.Δ (K.Id E.left-term E.right-term)
  witness = E.proof

-- The first clause of the square disappears on the diagonal.
-- Compare the surviving occurrence with an independent fresh check,
-- even though its ordinal in the new cover has changed.
module Diagonal where
  open import Evidence.Decision using (nat?)
  open import Cartesian.Faces using (Dim) renaming (end to endpoint)
  open import Cartesian.CallDefinitions using (module Shape)

  pack = program (fn (rigid type ∷ rigid type ∷ []) (meta 0 ∷ []) (rigid list ∗ meta 1)) empty
  side = apply 3 (Call.elaborate pack) omitted (give (kept x) end)
  box : Code → Tree
  box u = delta (invoke 3 (int ∷ u ∷ []) (x ∷ []) (type ∷ type ∷ int ∷ []) (list ∙ u) (hit (nil u)))
    pack (C.embed (list ∙ u)) (k x ∷ C.embed u ∷ name 1 ∷ [])
  φ = join (meet (at 0 true) (at 1 false)) (at 0 false)
  observed = wall 0 (list ∙ int) (list ∙ bool)
    ((((0 , true) ∷ (1 , false) ∷ []) , box bool) ∷ (((0 , false) ∷ []) , box int) ∷ [])

  square = boundary (canonical Γ) side 0 (list ∙ int) (list ∙ bool) φ
  accepted = Side.certificate square {o = Γ , observed} refl ok

  module Restricted (X : Code → Set) where
    module O = Model.Open Γ ok X
    open Kernel.InFrame O.frame using (is-type)
    module WallValue = Side.Kernel.AtRow.AtType square O.frame accepted
      (Shape.up Shape.here) refl (is-type refl) using (application; after)

    private
      diagonal : ℕ → Dim ℕ
      diagonal _ = var 0
      at-zero : ℕ +ᵈ ⊥ → Dim ℕ
      at-zero _ = endpoint false

    open Side.Kernel.Recheck square O.frame accepted {Y = ⊥} nat? diagonal (λ ())
      using (sufficient; rechecked)
    fresh = sufficient (λ ())
    rerun = rechecked fresh
    used : fst (Side.Kernel.at-assignment square O.frame accepted at-zero (inr refl)) ≡ 1
    used = refl
    module Again = Side.Kernel.Recheck.Accepted.AtPoint square O.frame accepted
      {Y = ⊥} nat? diagonal (λ ()) fresh at-zero (inr refl) (inr refl)
      using (same-tree; module AtPosition)
    open Again public using (same-tree)
    open Again.AtPosition.AtType (Shape.up Shape.here) refl (is-type refl) public using (commutes)

    value-after : ∀ {g} {Ω : K.Ctx g} (σ : K.Sub Ω O.Δ) (γ : M.Env Ω) →
      M.sound (K._⟨_⟩ WallValue.application σ) γ ≡ []
    value-after = WallValue.after
