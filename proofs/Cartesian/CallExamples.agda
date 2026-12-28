{-# OPTIONS --safe --without-K --two-level #-}

-- static/accept/dependent-implicit-call.sp, including the complete
-- implicit vector and the local keys retained in the call.
module Cartesian.CallExamples where

open import Cartesian.CallReplay
open import Agda.Primitive using (SSetω)
open import Cartesian.Faces using (end)
open import Evidence.Decision using (nat?)
open import Cartesian.CallContext
open import Arithmetic.Integer using (ℤ; pos)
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

module Line = Side Γ 0 build rhs 0 (list ∙ int) (list ∙ bool) both using (replay; module Kernel)
built : Code → Call
built t = invoke 0 (int ∷ t ∷ []) (x ∷ q ∷ [])
  (type ∷ type ∷ int ∷ index int ∷ []) (list ∙ t) (hit (nil t))
observed : Line.replay ≡ hit (Γ , boundary 0 (list ∙ int) (list ∙ bool)
  ((((0 , false) ∷ []) , built int) ∷
   (((0 , true) ∷ []) , built bool) ∷ []))
observed = refl

module Recall = Direct Γ 1 recall (args [] (q ∷ [])) miss using (replay; verified; module Kernel)
recalled = invoke 1 (int ∷ x ∷ []) (q ∷ []) (type ∷ int ∷ index int ∷ []) int (hit (named x))
inferred : Recall.replay ≡ hit (Γ , returned recalled int)
inferred = refl
module Same = Compare Γ 1 recall (args [] (q ∷ [])) x using (replay; module Kernel)
same : Same.replay ≡ hit (Γ , assertion recalled int x)
same = refl
module Different = Compare (int ∷ int ∷ index int ∷ []) 0 recall
  (args [] (local 2 ∷ [])) (local 1) using (impossible)
distinct = Different.impossible refl

module Explicit = Direct Γ 1 recall (args (miss ∷ hit x ∷ []) (q ∷ [])) miss using (replay)
supplied : Explicit.replay ≡ Recall.replay
supplied = refl
module Indexed = Direct Γ 2 forward rhs miss using (replay; module Kernel)
indexed : Indexed.replay ≡ hit (Γ , returned
  (invoke 2 (int ∷ []) (x ∷ q ∷ []) (type ∷ int ∷ index int ∷ []) (index int) (hit (named q))) (index int))
indexed = refl
module Nested = Direct Γ 0 build (args (miss ∷ hit (list ∙ bool) ∷ []) (x ∷ q ∷ []))
  (hit (list ∙ (list ∙ bool))) using (replay)
nested : Nested.replay ≡ hit (Γ , returned (built (list ∙ bool)) (list ∙ (list ∙ bool)))
nested = refl

-- No result hint and no ordinary operand. x : Int is the sole
-- source for the earlier placeholder A.
module FromInput = Direct (int ∷ []) 3 pick (args (miss ∷ hit x ∷ []) []) miss using (replay; module Kernel)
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
data SameTerm {A : K.Ty Δ lzero} (x : K.Tm Δ A) :
    ∀ {B : K.Ty Δ lzero} → K.Tm Δ B → SSetω where
  instance
    same-term : SameTerm x x

record Computes {A B : K.Ty Δ lzero} (input : K.Tm Δ B) (output : K.Tm Δ A) : SSetω where
  constructor computes
  field
    applied : K.Tm Δ A
    actual : SameTerm input applied
    reduces : K._≃_ applied output
    evidence : K.Tm Δ (K.Id applied output)

check-reduction : ∀ {A B : K.Ty Δ lzero} {x : K.Tm Δ A} {t o : K.Tm Δ B} →
  K._≃_ t o → K.Tm Δ (K.Id t o) → ⦃ _ : SameTerm x o ⦄ → Computes t x
check-reduction {t = t} r idp ⦃ same-term ⦄ = computes t same-term r idp

module Open where
  first = value int x
  second = proof int x q
  module Checked = Line.Kernel observed using (module Point; stable; source-trace)
  normals : Elaborated.Exact (elaborate build) Checked.source-trace
  normals = Elaborated.exact (elaborate build) Checked.source-trace
  open Checked public using (stable)

  module Left = Checked.Point (λ _ → end {⊥} false) (inl refl)
  module Right = Checked.Point (λ _ → end {⊥} true) (inr refl)
  nil-value : ∀ u {t} → K._≃_ t (K.nil {A = T u}) → ∀ γ → M.sound t γ ≡ []
  nil-value u e γ = cong (λ f → f γ) (M.computation e)

  left-value = nil-value int Left.reduces
  right-value = nil-value bool Right.reduces

  module Recovered = Recall.Kernel inferred using (term; reduces)
  returns-input : K._≃_ Recovered.term first
  returns-input = Recovered.reduces
  module Asserted = Same.Kernel same using (term; reflexivity)
  recall-value : K.Tm Δ (K.Id Asserted.term first)
  recall-value = Asserted.reflexivity

  module Witness = Compare Γ 2 forward rhs q using (module Kernel)
  module Returned = Witness.Kernel refl using (term; reflexivity; reduces)
  forwarding : Computes Returned.term second
  forwarding = check-reduction Returned.reduces Returned.reflexivity

  module Picked = FromInput.Kernel from-input using (term; reduces)
  returns-only : K._≃_ Picked.term first
  returns-only = Picked.reduces

  -- Instantiate the table at the small carriers in the actual examples.
  -- Values outside the checked context are never used by the two calls.
  small-carrier : Code → Σ Set (λ A → A)
  small-carrier (ref 1) = ℤ , pos 0
  small-carrier (ref 2) = Bool , false
  small-carrier (ref 3 ∙ t) = List (fst (small-carrier t)) , []
  small-carrier _ = ⊤ , tt
  X = λ t → fst (small-carrier t)
  unused = λ t → snd (small-carrier t)

  module Actual (a : Locals.Assignment Γ X) where
    open Locals.Extend Γ X a unused using (returns-value; returns-proof)
    slot : Locals.Slot Γ X int x
    slot = refl , refl

    recovered = returns-value int x slot returns-input
    carried = returns-proof int x slot q refl (Computes.reduces forwarding)

-- Even two locals at the same type and two proofs at exactly the
-- same index must retain their own positions.
module Repeated where
  y = local 1
  w = local 3
  ii = id-type ∙ int ∙ y ∙ y
  env = int ∷ int ∷ ii ∷ ii ∷ []
  module Other = Direct env 1 recall (args [] (w ∷ [])) miss using (module Kernel)
  module OtherValue = Other.Kernel refl using (term; reduces; source-trace)
  other-normal : Elaborated.Exact (elaborate recall) OtherValue.source-trace
  other-normal = Elaborated.exact (elaborate recall) OtherValue.source-trace
  keeps-y : K._≃_ OtherValue.term (value int y)
  keeps-y = OtherValue.reduces
  module Last = Compare env 2 forward (args [] (y ∷ w ∷ [])) w using (module Kernel)
  module LastProof = Last.Kernel refl using (term; reflexivity; reduces; source-trace)
  last-normal : Elaborated.Exact (elaborate forward) LastProof.source-trace
  last-normal = Elaborated.exact (elaborate forward) LastProof.source-trace
  keeps-w : Computes LastProof.term (proof int y w)
  keeps-w = check-reduction LastProof.reduces LastProof.reflexivity

  module Actual (a : Locals.Assignment env Open.X) where
    open Locals.Extend env Open.X a Open.unused using (returns-value; returns-proof)
    slot : Locals.Slot env Open.X int y
    slot = refl , refl

    recovered = returns-value int y slot keeps-y
    carried = returns-proof int y slot w refl (Computes.reduces keeps-w)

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
  module Square = Side env 0 build given 1 (list ∙ bool) (list ∙ int) guard using (inputs; module Kernel)
  module Checked = Square.Kernel refl using (module Recheck)
  module Cut = Checked.Recheck {Y = ⊥} nat? (λ _ → var 0) (λ ())
    using (sufficient; rechecked; module Accepted)
  fresh = Cut.sufficient (λ ())
  rerun = Cut.rechecked fresh
  module Again = Cut.Accepted fresh using (commutes; fresh)
  open Again public using (commutes)
  surviving : Square.inputs (fst Again.fresh) ≡ bool ∷ bool ∷ []
  surviving = refl
