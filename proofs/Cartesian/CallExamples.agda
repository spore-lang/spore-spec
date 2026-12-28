{-# OPTIONS --safe --without-K --two-level #-}

-- static/accept/dependent-implicit-call.sp, including the complete
-- implicit vector and the local keys retained in the call.
module Cartesian.CallExamples where

open import Cartesian.CallReplay
open import Agda.Primitive using (SSetω)
open import Cartesian.Faces using (end)
open import Evidence.Decision using (nat?)
open import Cartesian.CallContext
open import Arithmetic.Integer using (ℤ)
import Syntax as K
import Model as M

sort = rigid type
self : Pattern → Pattern
self x = rigid id-type ∗ meta 0 ∗ x ∗ x

-- build[A : Type, B : Type](x : A, p : Id[A,x,x]) -> List[B] { [] }
build = program (fn (sort ∷ sort ∷ []) (meta 0 ∷ self (prior 0) ∷ []) (rigid list ∗ meta 1)) empty

-- recall[A : Type, x : A](p : Id[A,x,x]) -> A { x }
recall = program (fn (sort ∷ meta 0 ∷ []) (self (meta 1) ∷ []) (meta 0)) (use 1)

-- forward[A : Type](x : A, p : Id[A,x,x]) -> Id[A,x,x] { p }
forward = program (fn (sort ∷ []) (meta 0 ∷ self (prior 0) ∷ []) (self (prior 0))) (use 0)

-- pick[A : Type, x : A]() -> A { x }
pick = program (fn (sort ∷ meta 0 ∷ []) [] (meta 0)) (use 0)

x q : Code
x = local 0
q = local 1
index = λ a → id-type ∙ a ∙ x ∙ x
Γ = int ∷ index int ∷ []
rhs = args [] (x ∷ q ∷ [])
both = join (at 0 false) (at 0 true)

module Line = Side Γ 0 build rhs 0 (list ∙ int) (list ∙ bool) both using (replay; locals; module Kernel)
built : Code → Call
built t = invoke 0 (int ∷ t ∷ []) (x ∷ q ∷ [])
  (type ∷ type ∷ int ∷ index int ∷ []) (list ∙ t) (hit (nil t))
observed : Line.replay ≡ hit (Γ , boundary 0 (list ∙ int) (list ∙ bool)
  ((((0 , false) ∷ []) , built int) ∷
   (((0 , true) ∷ []) , built bool) ∷ []))
observed = refl

module Recall = Direct Γ 1 recall (args [] (q ∷ [])) miss using (replay; verified; locals; module Kernel)
recalled = invoke 1 (int ∷ x ∷ []) (q ∷ []) (type ∷ int ∷ index int ∷ []) int (hit (named x))
inferred : Recall.replay ≡ hit (Γ , returned recalled int)
inferred = refl
module Same = Compare Γ 1 recall (args [] (q ∷ [])) x using (replay; locals; module Kernel)
same : Same.replay ≡ hit (Γ , assertion recalled int x)
same = refl
module Different = Compare (int ∷ int ∷ index int ∷ []) 0 recall
  (args [] (local 2 ∷ [])) (local 1) using (impossible)
distinct = Different.impossible refl

module Explicit = Direct Γ 1 recall (args (miss ∷ hit x ∷ []) (q ∷ [])) miss using (replay)
supplied : Explicit.replay ≡ Recall.replay
supplied = refl
module Indexed = Direct Γ 2 forward rhs miss using (replay; locals; module Kernel)
indexed : Indexed.replay ≡ hit (Γ , returned
  (invoke 2 (int ∷ []) (x ∷ q ∷ []) (type ∷ int ∷ index int ∷ []) (index int) (hit (named q))) (index int))
indexed = refl
module Nested = Direct Γ 0 build (args (miss ∷ hit (list ∙ bool) ∷ []) (x ∷ q ∷ []))
  (hit (list ∙ (list ∙ bool))) using (replay)
nested : Nested.replay ≡ hit (Γ , returned (built (list ∙ bool)) (list ∙ (list ∙ bool)))
nested = refl

-- No result hint and no ordinary operand. x : Int is the sole
-- source for the earlier placeholder A.
module FromInput = Direct (int ∷ []) 3 pick (args (miss ∷ hit x ∷ []) []) miss using (replay; locals; module Kernel)
from-input : FromInput.replay ≡ hit ((int ∷ []) , returned
  (invoke 3 (int ∷ x ∷ []) [] (type ∷ int ∷ []) int (hit (named x))) int)
from-input = refl

-- The second actual must mention x itself. Another value of exactly
-- the same type is not sufficient.
module WrongIndex = Side (int ∷ int ∷ (id-type ∙ int ∙ (local 1) ∙ (local 1)) ∷ [])
  0 build (args [] (x ∷ local 2 ∷ [])) 0 (list ∙ int) (list ∙ bool) both using (impossible)
wrong-index = WrongIndex.impossible refl
module WrongResult = Side Γ 0 build (args (miss ∷ hit int ∷ []) (x ∷ q ∷ []))
  0 (list ∙ int) (list ∙ bool) both using (impossible)
wrong-result = WrongResult.impossible refl
-- One and the same implicit variable occurs twice in the domain.
module Conflict = Direct (int ∷ int ∷ (id-type ∙ int ∙ x ∙ local 1) ∷ []) 1 recall
  (args [] (local 2 ∷ [])) miss using (impossible)
conflict = Conflict.impossible refl
module Missing = Direct Γ 0 build rhs miss using (impossible)
no-default = Missing.impossible refl
module WrongArity = Direct Γ 0 build (args (hit int ∷ []) (x ∷ q ∷ [])) (hit (list ∙ bool)) using (impossible)
wrong-arity = WrongArity.impossible refl

-- A malformed external context can propose a unique but ill-kinded
-- solution. Recovering [Int, b] is insufficient when b : Bool.
module BadClassifier = Direct (bool ∷ (id-type ∙ int ∙ x ∙ x) ∷ [])
  1 recall (args [] (q ∷ [])) miss using (impossible)
wrong-kind = BadClassifier.impossible refl

-- Match the actual application and the exact return variable before
-- exposing the conversion at their common type. This keeps the large
-- open substitution folded. SameTerm has no rule for equal inhabitants.
data SameTerm {d} {Δ : K.Ctx d} {A : K.Ty Δ lzero} (x : K.Tm Δ A) :
    ∀ {B : K.Ty Δ lzero} → K.Tm Δ B → SSetω where
  instance
    same-term : SameTerm x x

record Computes {d} {Δ : K.Ctx d} {A B : K.Ty Δ lzero} (input : K.Tm Δ B) (output : K.Tm Δ A) : SSetω where
  constructor computes
  field
    applied : K.Tm Δ A
    actual : SameTerm input applied
    reduces : K._≃_ applied output
    evidence : K.Tm Δ (K.Id applied output)

check-reduction : ∀ {d} {Δ : K.Ctx d} {A B : K.Ty Δ lzero} {x : K.Tm Δ A} {t o : K.Tm Δ B} →
  K._≃_ t o → K.Tm Δ (K.Id t o) → ⦃ _ : SameTerm x o ⦄ → Computes t x
check-reduction {t = t} r idp ⦃ same-term ⦄ = computes t same-term r idp

module Open where
  open Caller Γ
  first = value int x (refl , refl)
  second = proof int x x (refl , refl) (refl , refl) q refl
  module Checked = Line.Kernel observed (Line.locals tt) using (module Point; stable; source-trace)
  normals : Elaborated.Exact (elaborate build) Checked.source-trace
  normals = Elaborated.exact (elaborate build) Checked.source-trace
  open Checked public using (stable)

  -- Recover the second row from the observed table. Keep the
  -- generated derivation folded while checking its implicit arguments.
  module Second = Elaborated.Exact.Row normals 1 {c = built bool} refl using (solution; computes; after)
  right-arguments : fst (snd Second.solution) ≡ int ∷ bool ∷ []
  right-arguments = refl

  module Left = Checked.Point (λ _ → end {⊥} false) (inl refl)
  module Right = Checked.Point (λ _ → end {⊥} true) (inr refl)
  nil-value : ∀ u {t} → K._≃_ t (K.nil {A = T u}) → ∀ γ → M.sound t γ ≡ []
  nil-value u e γ = cong (λ (f : ∀ ρ → List (M.interpret (T u) ρ)) → f γ) (M.computation e)

  left-value = nil-value int Left.reduces
  right-value = nil-value bool Right.reduces

  module Recovered = Recall.Kernel inferred (Recall.locals tt) using (term; reflexivity; reduces)
  returns-input : Computes Recovered.term first
  returns-input = check-reduction Recovered.reduces Recovered.reflexivity

  module Asserted = Same.Kernel same (Same.locals tt) using (term; reflexivity; reduces)
  recall-value : Computes Asserted.term first
  recall-value = check-reduction Asserted.reduces Asserted.reflexivity

  module Witness = Compare Γ 2 forward rhs q using (locals; module Kernel)
  module Returned = Witness.Kernel refl (Witness.locals tt) using (term; reflexivity; reduces)
  forwarding : Computes Returned.term second
  forwarding = check-reduction Returned.reduces Returned.reflexivity

  module Picked = FromInput.Kernel from-input (FromInput.locals tt) using (term; reflexivity; reduces)
  returns-only : Computes Picked.term (Caller.value (int ∷ []) int x (refl , refl))
  returns-only = check-reduction Picked.reduces Picked.reflexivity

  -- Small carriers need no choice of default inhabitant.
  X : Code → Set
  X (ref 1) = ℤ
  X (ref 2) = Bool
  X (ref 3 ∙ t) = List (X t)
  X _ = ⊥

  module Actual (a : Assignment X) where
    open Reading a using (returns-value; returns-proof)
    slot : Slot Γ int x
    slot = refl , refl

    recovered = returns-value int x slot (Computes.reduces returns-input)
    carried = returns-proof int x x slot slot q refl (Computes.reduces forwarding)
    on-right = Second.computes a

-- Even two locals at the same type and two proofs at exactly the
-- same index must retain their own positions.
module Repeated where
  y = local 1
  w = local 3
  ii = id-type ∙ int ∙ y ∙ y
  env = int ∷ int ∷ ii ∷ ii ∷ []
  open Caller env
  module Other = Direct env 1 recall (args [] (w ∷ [])) miss using (locals; module Kernel)
  module OtherValue = Other.Kernel refl (Other.locals tt) using (term; reduces; reflexivity; source-trace)
  other-normal : Elaborated.Exact (elaborate recall) OtherValue.source-trace
  other-normal = Elaborated.exact (elaborate recall) OtherValue.source-trace
  keeps-y : Computes OtherValue.term (value int y (refl , refl))
  keeps-y = check-reduction OtherValue.reduces OtherValue.reflexivity
  module Last = Compare env 2 forward (args [] (y ∷ w ∷ [])) w using (locals; module Kernel)
  module LastProof = Last.Kernel refl (Last.locals tt) using (term; reflexivity; reduces; source-trace)
  last-normal : Elaborated.Exact (elaborate forward) LastProof.source-trace
  last-normal = Elaborated.exact (elaborate forward) LastProof.source-trace
  keeps-w : Computes LastProof.term (proof int y y (refl , refl) (refl , refl) w refl)
  keeps-w = check-reduction LastProof.reduces LastProof.reflexivity

  module Input = Elaborated.Exact.Row other-normal 0 refl using (computes)
  module Given = Elaborated.Exact.Row last-normal 0 refl using (computes)
  module Actual (a : Assignment Open.X) where
    recovered = Input.computes a
    carried = Given.computes a

  -- Returning w fails the goal forward(x, w) ~= v even at the same index.
  module WrongWitness = Compare (int ∷ index int ∷ index int ∷ []) 0 forward
    (args [] (x ∷ local 2 ∷ [])) q using (impossible)
  wrong-witness = WrongWitness.impossible refl

-- Compare fresh inference after identifying the axes. Only the second
-- original clause survives. A coordinate not mentioned by the faces
-- can remain free.
module Diagonal where
  guard = join (meet (at 1 true) (at 0 false))
    (meet (meet (at 0 false) (at 1 false)) (at 0 false))
  env = bool ∷ index bool ∷ []
  given = args (hit bool ∷ miss ∷ []) (x ∷ q ∷ [])
  module Square = Side env 0 build given 1 (list ∙ bool) (list ∙ int) guard using (inputs; locals; module Kernel)
  module Checked = Square.Kernel refl (Square.locals tt) using (module Recheck)
  module Cut = Checked.Recheck {Y = ⊥} nat? (λ _ → var 0) (λ ())
    using (sufficient; rechecked; module Accepted)
  fresh = Cut.sufficient (λ ())
  rerun = Cut.rechecked fresh
  module Again = Cut.Accepted fresh using (commutes; fresh)
  open Again public using (commutes)
  surviving : Square.inputs (fst Again.fresh) ≡ bool ∷ bool ∷ []
  surviving = refl

-- Two ordered endpoints and two independent witnesses at the same
-- type. Returning the right endpoint does not give a conversion to the
-- left, even in the presence of a proof that connects them.
module Endpoints where
  y = local 1
  v = local 2
  w = local 3
  path = id-type ∙ int ∙ x ∙ y
  env = int ∷ int ∷ path ∷ path ∷ []
  open Caller env

  parameters = sort ∷ meta 0 ∷ meta 0 ∷ []
  relation = rigid id-type ∗ meta 0 ∗ meta 1 ∗ meta 2
  finish = program (fn parameters (relation ∷ []) (meta 0)) (use 1)
  carry = program (fn (parameters ++ relation ∷ []) [] relation) (use 0)
  supplied-proof = args (miss ∷ miss ∷ miss ∷ hit w ∷ []) []

  module Endpoint = Compare env 0 finish (args [] (w ∷ [])) y using (locals; module Kernel)
  module Last = Endpoint.Kernel refl (Endpoint.locals tt) using (source-trace)
  module Returned = Elaborated.Exact.Row (Elaborated.exact (elaborate finish) Last.source-trace)
    0 refl using (term; reflexivity; reduces)
  returns-y : Computes Returned.term (value int y (refl , refl))
  returns-y = check-reduction Returned.reduces Returned.reflexivity

  module Selected = Compare env 1 carry supplied-proof w using (locals; module Kernel)
  module Proof = Selected.Kernel refl (Selected.locals tt) using (source-trace)
  module Passed = Elaborated.Exact.Row (Elaborated.exact (elaborate carry) Proof.source-trace)
    0 refl using (term; reflexivity; reduces)
  returns-w : Computes Passed.term (proof int x y (refl , refl) (refl , refl) w refl)
  returns-w = check-reduction Passed.reduces Passed.reflexivity

  module OtherPoint = Compare env 0 finish (args [] (w ∷ [])) x using (impossible)
  module OtherProof = Compare env 1 carry supplied-proof v using (impossible)
  no-reflection = OtherPoint.impossible refl
  no-proof-swap = OtherProof.impossible refl

  -- Supply arbitrary points and arbitrary identifications between them.
  -- Only the source addresses are inspected. The carrier may have
  -- higher paths and no global proof-irrelevance property.
  module AssignmentAt {A : Set} (a b : A) (p r : a ≡ b) where
    private
      pick-value : Code → A
      pick-value (ref 5) = a
      pick-value _ = b

      at-type : ∀ u l m → hit (id-type ∙ u ∙ l ∙ m) ≡ hit path → a ≡ b → pick-value l ≡ pick-value m
      at-type u l m e z = subst (λ t → pick-value (fst (snd (parts t))) ≡ pick-value (snd (snd (parts t))))
        (sym (inj e)) z

      pick-proof : ∀ u l m t → About env u l m t → pick-value l ≡ pick-value m
      pick-proof u l m t e with origin env t | e
      ... | bound-at 2 | h = at-type u l m h p
      ... | bound-at 3 | h = at-type u l m h r
      ... | bound-at 0 | ()
      ... | bound-at 1 | ()
      ... | bound-at (suc (suc (suc (suc i)))) | ()
      ... | small | ()
      ... | unknown | ()

      actual : Assignment (λ _ → A)
      Assignment.local-value actual _ t _ = pick-value t
      Assignment.local-proof actual u l m _ _ = pick-proof u l m
      open Reading actual using (returns-value; returns-proof)

    reads-y = trans (returns-value int y (refl , refl) (Computes.reduces returns-y)) (refl {x = b})
    reads-w = trans (returns-proof int x y (refl , refl) (refl , refl) w refl (Computes.reduces returns-w))
      (refl {x = r})

-- A classifier is checked before its own binder is in scope, even
-- when both names occur later in the full set of annotations.
module OutOfOrder where
  bad = id-type ∙ int ∙ local 1 ∙ local 1 ∷ int ∷ []
  rejected : ¬ Context.Typed [] bad
  rejected (inl () , _)
  rejected (inr (inl ()) , _)
  rejected (inr (inr (_ , (_ , ()) , _)) , _)
