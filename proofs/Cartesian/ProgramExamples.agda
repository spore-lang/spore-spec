{-# OPTIONS --safe --without-K --two-level #-}

-- Closed checks also run without a compiler checkout. In particular
-- the code and the value of a computed result need no partial reader
-- or assumption that the application of an external function succeeds.
module Cartesian.ProgramExamples where

open import Foundation
open import Inference.Program.Syntax renaming (closed-program to D)
open Language ⊥ hiding (body; result; domains)

open import Inference.Program.Motive D
import Inference.Program.Clauses D as Rows′
import Inference.Program.TypeFamily D as F
import Inference.Program.Observation D as O
import Inference.Program.Instantiation D as Instance
import Cartesian.ProgramBranches D as B
import Cartesian.ProgramGoal D as Goal
import Kernel.Pattern as P
import Cartesian.ProgramIndexed D as I
import Cartesian.ProgramSignature D as S
import Cartesian.ProgramResult D as R
import Cartesian.ProgramElimination D as E
import Syntax as K
import Model as M

-- eliminate-tuple-tag. The two open constants in the type definition
-- are Unit and Bool. Looking up the result on p.0 introduces one more
-- slot than checking the definition on the tag alone.
module Tagged where
  names = T.rigid unit-type ∷ T.rigid bool-type ∷ []
  rs = arm (test true) done (var 2) (arm (test false) done (var 1) end)
  module Tag = F.ByTag 48 names rs
  spec = Tag.domains′ (Tag.Types.recover tt) tt tt
  module Shape = Tag.Domains spec
  module Open = I.Split spec {Γ = K.ε} S.unit S.boolean using (V; module Project)

  select = match (var 0) (arm (fields tuple (test true) bind) done (var 0)
                         (arm (fields tuple (test false) bind) done (var 0) end))
  classifier = match Tag.first rs
  reader = R.question names classifier select
  complete = Rows′.Check.recover 48 reader Shape.view tt

  l : R.Selection 48 names classifier select Shape.lower 1 (neutral 0)
  l = R.selected tt refl tt refl refl refl refl
  h : R.Selection 48 names classifier select Shape.upper 2 (neutral 0)
  h = R.selected tt refl tt refl refl refl refl

  encode : E.Codec Open.V
  encode (_ , false) x = one
  encode (_ , true) x = flag x

  decode : Value → Set
  decode (neutral 1) = Bool
  decode _ = ⊤

  module Project = Open.Project l h encode
  module Run = Project.After K.ident tt neutral (λ X v → X ≡ decode v) refl refl

  -- Every closed input has the right returned type and value, even if
  -- neither the input nor its first projection is in normal form.
  correct = Run.eliminate
  type-conversion = λ s → B.Outcome.conversion (R.Answer.classifier (correct s))
  value-conversion = λ s → B.Outcome.conversion (R.Answer.result (correct s))

-- Reordering two independent fields also changes the callback's
-- result. The fact that one later substitution can equate the fields
-- gives no conversion at the original generic caller.
module Order where
  open T using (_∗_; prior; fn)
  a = abstract-name 4
  c = abstract-name 5
  shape = form product′ (a ∷ a ∷ [])
  call = match (var 0) (arm (fields tuple bind bind) done (app (app (var 3) (var 1)) (var 0)) end)
  query = source (Constructor.handler-type shape (c ∗ prior 0) ∷ []) (direct (c ∗ prior 0)) call
  module Bad = Review.Found 48 query shape tt
  denied : ¬ Bad.Check.Derivation
  denied = Bad.reject refl

  reverse = fn [] (a ∷ a ∷ []) (c ∗ (node 1 ∗ prior 1 ∗ prior 0))
  good = source (reverse ∷ []) (direct (c ∗ prior 0)) call
  module Good = Review.Found 48 good shape tt
  accepted = Good.accept refl

  -- Both inputs later map to a single index. The positive derivation
  -- specializes, but the earlier refutation does not.
  collapse : ℕ ⊎ ℕ → T.Code
  collapse (inl 6) = T.ref (inl 5)
  collapse x = T.ref x
  module Changed = Sp.Under collapse
  valid = Good.Checked.After.converted accepted collapse
  same-later : Changed.act (Bad.Inferred.obtained refl) ≡ Changed.act Bad.expected
  same-later = refl

  -- A concrete substitution, including a closure outside the fields.
  -- 5 is both the first free code and the magnitude of this literal.
  -- Once supplied it stays a literal, even at a repeated position.
  values = lit (pos 5) ∷ lit (pos 5) ∷ []
  module Given = Instance.Checked Good.evidence accepted values refl
    (λ { here → _ , refl ; (there here) → _ , refl ; (there (there ())) }) (λ _ → closure (var 0) [])
  inputs-read = Given.source-arguments
  goal-read = Given.source-subject
  conversion = Given.converted

  -- Execute that same accepted call on distinct inputs. The first
  -- supplied operand is false. The callback returns the second, true.
  -- The machine run and the specialized typing below share one witness.
  module Concrete where
    open import Inference.Program.Machine D using (move)
    import Kernel.Spine as Spine
    open K using (_▻_; _[_])

    X : K.Ty K.ε lzero
    X = K.Bool
    bit-field : S.Field 0 a X
    bit-field = S.parameter 0 X
    both = K.Σ X (X [ K.wk ])

    related : E.Relation (K.Bool {Γ = K.ε ▻ both}) lzero
    related _ b v = flag b ≡ v
    encode : E.Codec X
    encode _ = flag
    module Swap = E.Exchange bit-field bit-field encode encode K.Bool related using (original; h′; target′)

    simplify : ∀ {g d e} {Γ : K.Ctx g} {Δ : K.Ctx d} {Ξ : K.Ctx e} (ρ : K.Sub Δ Γ) (τ : K.Sub Ξ Δ) →
      (K.Bool [ ρ ] [ τ ]) K.≈ K.Bool
    simplify ρ τ = K.chain (K.under (K.sub-Bool ρ) τ) (K.sub-Bool τ)

    inputs = P.next {A = X} {σ = K.ident} {h = P.last {A = X [ K.wk ]}}
      (K.bit true) (K.rev K.identity)
      (P.final (K.bit false) (K.rev (simplify K.wk _)))
    subject : K.Tm K.ε both
    subject = K.cast K.identity (P.Literal.term inputs)

    body′ : K.Tm K.ε (P.arrows Swap.h′ Swap.target′)
    body′ = K.lam (K.lam (K.cast (K.chain (simplify K.wk K.wk)
      (K.rev (simplify (P.pack (S.Layout.telescope Swap.original)) (K.exchange X X)))) K.top))

    proof = B.Exchange.Checked.With.result {48} good {a} {a} (c ∗ prior 0) 0 tt refl
      bit-field bit-field refl refl refl refl (Goal.Read.plain (S.Layout.telescope Swap.original) 1 K.Bool)
      encode encode related body′ K.ident tt {s = subject} Spine.fixed
      (λ _ → closure (lam unit (var 0)) [])
      (λ y → closure (var 0) (flag y ∷ []) , (λ k p → move refl (move refl p)) , λ x →
           flag x , (λ k p → move refl (move refl p)) , refl)

    module Run = B.Evaluation (B.Presented.Verified.answer proof) using (output; conversion; module Readable)
    selected : Run.output ≡ flag true
    selected = refl
    module AtInput = Run.Readable
      (λ { here → _ , refl ; (there here) → _ , refl ; (there (there ())) })
      using (received; source-arguments; converted)

  -- One selected leaf cannot certify a match with another, unreachable
  -- result site. A budget exhausted before selection is also inconclusive.
  shadowed = source [] (direct a) (match (var 0)
    (arm (fields tuple bind wild) done (var 0) (arm wild done sole end)))
  missing : Rows′.Check.verify 48 shadowed (Rows′.record′ (Constructor.types shape)) ≡ miss
  missing = refl
  exhausted : Review.inspect 0 good shape ≡ miss
  exhausted = refl

  -- Changing the operand order keeps all four argument classifiers
  -- equal. Neither that change nor skipping an argument is invisible.
  module Audit = O.Compare Good.evidence
  open T using (ref; _∙_)
  A p target : T.Code
  A = ref (inr 5)
  p = ref (inl 1) ∙ ref (inl 5) ∙ ref (inl 6)
  target = ref (inr 6) ∙ p
  capture : List (Value × T.Code)
  capture = (neutral 0 , A) ∷ (neutral 1 , A) ∷ []
  visit : ℕ → O.Visit
  visit = λ i → O.argument (neutral i) A A true
  done′ : O.Visit
  done′ = O.result (neutral 2) (neutral 1 ∷ neutral 0 ∷ []) target target true
  observed : List O.Visit → O.Report
  observed = λ xs → O.report (0 ∷ []) p (A ∷ A ∷ []) capture xs true
  original : O.Report
  original = observed (visit 1 ∷ visit 0 ∷ done′ ∷ [])
  exact : Audit.Agrees original
  exact = Audit.certify refl

  -- Even a report with the correct calls and verdict must keep the
  -- two local bindings in their original lexical order.
  missing-locals : ¬ Audit.Agrees (record original { locals = [] })
  missing-locals a with Audit.unique a exact
  ... | ()

  swapped-locals : ¬ Audit.Agrees (record original { locals = (neutral 1 , A) ∷ (neutral 0 , A) ∷ [] })
  swapped-locals a with Audit.unique a exact
  ... | ()

  wrong-order : ¬ Audit.Agrees (observed (visit 0 ∷ visit 1 ∷ done′ ∷ []))
  wrong-order a with Audit.Agrees.calls a
  ... | ()
  skipped : ¬ Audit.Agrees (observed (visit 1 ∷ done′ ∷ []))
  skipped a with Audit.Agrees.calls a
  ... | ()

-- eliminate-case-tag-family. Choose the motive of the final projection
-- and implement *both* callbacks, instead of postulating their behavior.
-- The From row binds sample before T. Calls still take T, sample, value.
-- The model may encode a type or an inhabitant non-injectively.
module Payload where
  import Cartesian.ProgramTagged D as Nested
  open import Inference.Program.Machine D using (move)

  names = T.rigid unit-type ∷ T.rigid bool-type ∷ []
  arguments′ = abstract-name 0 ∷ T.prior 0 ∷ []
  clauses = arm (tag right (fields tuple bind omitted)) done (var 0)
           (arm (tag left wild) done (var 2) end)
  module Family = F.ByCases 64 names clauses [] arguments′
  spec = Family.domains′ (Family.Types.recover tt) tt tt
  module Shape = Family.Domains spec

  fixed : S.Layout K.ε []
  fixed = S.layout S.empty
  from : S.Layout K.ε arguments′
  from = S.layout (S.more S.universe (S.last S.decode))
  first-class : Nested.Classifier fixed names 1 (abstract-name 3) _
  first-class = Nested.constant 1 refl S.boolean
  other-class : Nested.Classifier from names 0 (T.prior 0) _
  other-class = Nested.decode (P.first P.last) (P.earlier P.newest K.wk)
  module View = Nested.Cases spec fixed from first-class other-class using (V; pair)
  open View

  take = app (app (app (var 5) (var 1)) (var 0)) (var 2)
  read = match (var 0)
    (arm (fields tuple (tag right (swapped tuple bind bind)) bind) done take
    (arm (fields tuple (tag left wild) bind) done (app (var 2) (var 0)) end))
  goal = abstract-name 4 T.∗ T.prior 0
  query = source (Constructor.handler-type Shape.lower goal ∷ Constructor.handler-type Shape.upper goal ∷ [])
    (direct goal) read
  complete = Rows′.Check.recover 64 query Shape.view tt
  l : B.Handler 64 query Shape.lower goal
  l = B.handler tt refl 0 refl refl refl refl
  h : B.Handler 64 query Shape.upper goal
  h = B.handler tt refl 1 refl refl refl refl

  first = K.Either (S.Layout.subject fixed) (S.Layout.subject from)
  split-pair = K.unpair first V
  C = V K.[ K.wk ] K.[ split-pair ]
  second : K.Tm (K.ε K.▻ pair) C
  second = K.top K.⟨ split-pair ⟩
  module Realize (type-code : Set → Value) (encode : (A : Set) → A → Value) where
    fs : E.Codecs (S.Layout.telescope from)
    fs = E.next (λ _ → type-code) (E.end′ (λ ρ → encode (snd ρ)))
    local = second K.⟨ K.at-pair first V ⟩

    -- The actual closures return the last supplied argument. Each pair
    -- of moves enters a closure and reads a variable or builds the next
    -- closure. Distinct payloads need not have distinct encodings.
    callbacks : Substitution
    callbacks 0 = closure (var 0) []
    callbacks (suc _) = closure (lam unit (lam unit (var 0))) []

    constants : Substitution
    constants 0 = type-code ⊤
    constants (suc _) = type-code Bool

    correct = Nested.Cases.Branches.FromBranches.After.Realized.checked
      spec fixed from first-class other-class l h (Goal.Read.plain (P.more P.last) 0 C)
      E.vacant fs (λ _ → encode Bool)
      (λ ρ → encode (fst (snd ρ))) (λ ρ x v → encode (M.interpret C ρ) x ≡ v)
      (local K.⟨ K.lift (K.at-left (S.Layout.subject from)) ⟩)
      (local K.⟨ K.lift (K.at-right (S.Layout.subject fixed)) ⟩)
      K.ident tt constants callbacks
      (λ z → encode Bool z , (λ k p → move refl (move refl p)) , refl)
      (λ X → closure (lam unit (var 0)) (type-code X ∷ []) , (λ k p → move refl (move refl p)) , λ x →
           closure (var 0) (encode X x ∷ type-code X ∷ []) , (λ k p → move refl (move refl p)) , λ y →
           encode X y , (λ k p → move refl (move refl p)) , refl)

    type-conversion = λ s → B.Outcome.conversion (fst (correct s))
    value-conversion = λ s → B.Evaluation.conversion (B.Presented.Verified.answer (snd (correct s)))

-- eliminate-tuple-inferred. A is Bool here. T is a value supplied by
-- the caller. The last conversion uses the actual x, including its cast.
module Inferred where
  import Kernel.Spine as Spine
  open T using (_∗_; prior)
  fields′ = abstract-name 4 ∷ abstract-name 0 ∷ prior 1 ∷ (abstract-name 2 ∗ prior 2 ∗ prior 2) ∷ []
  shape = form product′ fields′
  query = source [] (direct (prior 2)) (match (var 0)
    (arm (fields tuple wild (fields tuple wild (fields tuple bind wild))) done (var 0) end))

  X = K.Bool {Γ = K.ε}
  schema : S.Layout K.ε fields′
  schema = S.layout (S.more (S.parameter 0 X) (S.more S.universe
    (S.more S.decode (S.last (S.identity S.newest S.newest)))))
  start = K.extend {A = X} K.ident (K.cast (K.rev K.identity) (K.bit true))
  typed = K.extend start (Spine.type-arg start X)
  fit = K.rev (Spine.instantiates start X)
  assemble : ∀ {δ} → P.Components (S.Layout.telescope schema) K.ident δ → K.Tm K.ε (S.Layout.subject schema)
  assemble xs = K.cast K.identity (P.Literal.term xs)
  subject = assemble (P.next (K.bit true) (K.rev K.identity)
    (P.next (K.code X) (K.rev (K.sub-U start))
      (P.next (K.bit false) fit (P.final (K.refl (K.bit false))
        (K.chain (K.Id-cast fit) (K.rev (Spine.indexed typed (K.cast fit (K.bit false)))))))))

  module Run (name : Set → Value) (encode : (A : Set) → A → Value) where
    fs : E.Codecs (S.Layout.telescope schema)
    fs = E.next (λ _ → flag) (E.next (λ _ → name)
      (E.next (λ ρ → encode (snd ρ)) (E.end′ (λ _ _ → one))))
    module Select = E.Source.Fields.Select {fuel = 48} query shape tt refl schema fs 2
      (P.skip (P.skip P.here)) refl refl refl using (module After)
    module Applied = Select.After K.ident {x = subject} Spine.fixed tt neutral
      using (actual; output; preserves; runs; conversion)
    selected : M.sound Applied.actual tt ≡ false
    selected = refl
    machine : Applied.output ≡ encode Bool false
    machine = sym Applied.preserves
    runs = Applied.runs
    conversion = Applied.conversion
