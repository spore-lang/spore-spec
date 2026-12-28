{-# OPTIONS --safe --without-K --two-level #-}

-- static/accept/dependent-implicit-call.sp, including the complete
-- implicit vector and the local keys retained in the call.
module Cartesian.CallExamples where

open import Cartesian.CallReplay
open import Cartesian.CallDefinitions
open import Cartesian.Faces using (end)
open import Evidence.Decision using (nat?)
open import Cartesian.CallContext
open import Cartesian.CallKernel nat? using (module ForCall)
open import Arithmetic.Integer using (ℤ; pos)
import Syntax as K
import Model as M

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

module Recall = Direct Γ 1 recall (args [] (q ∷ [])) miss using (replay; module Kernel)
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

module Open where
  open ForContext Γ using (module B)
  first = value int x
  second = proof int x q
  module Checked = Line.Kernel observed using (typed; stable; observation; outcomes)
  normals : Match.Exact Checked.outcomes Checked.observation
  normals = Match.exact Checked.outcomes Checked.observation
  open Checked public using (stable)

  module Left = B.Compiled (Checked.typed (λ _ → end {⊥} false) (inl refl))
  module Right = B.Compiled (Checked.typed (λ _ → end {⊥} true) (inr refl))
  left : K.Tm Δ (K.List (T int))
  left = Left.term
  right : K.Tm Δ (K.List (T bool))
  right = Right.term
  left-value : ∀ γ → M.sound left γ ≡ []
  left-value = Left.preserves K.ident
  right-value : ∀ γ → M.sound right γ ≡ []
  right-value = Right.preserves K.ident

  module Recovered = Recall.Kernel inferred using (term; reduces; preserves)
  returns-input : K._≃_ Recovered.term first
  returns-input = Recovered.reduces
  module Asserted = Same.Kernel same using (term; reflexivity)
  recall-value : K.Tm Δ (K.Id Asserted.term first)
  recall-value = Asserted.reflexivity

  module Forwarded = Indexed.Kernel indexed using (term; reduces; preserves)
  returns-evidence : K._≃_ Forwarded.term second
  returns-evidence = Forwarded.reduces
  module Witness = Compare Γ 2 forward rhs q using (module Kernel)
  module Returned = Witness.Kernel refl using (term; reflexivity)
  forward-proof : K.Tm Δ (K.Id Returned.term second)
  forward-proof = Returned.reflexivity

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
    open Locals.Assignment a
    open Locals.Extend Γ X a unused
    slot : Locals.Slot Γ X int x
    slot = refl , refl

    recovered : M.sound Recovered.term env ≡ local-value int x slot
    recovered = trans (Recovered.preserves K.ident env) (reads-value int x slot)

    carried : subst (λ z → z ≡ z) (reads-value int x slot) (M.sound Forwarded.term env) ≡
      local-proof int x slot q refl
    carried = trans (cong (subst (λ z → z ≡ z) (reads-value int x slot))
      (Forwarded.preserves K.ident env)) (reads-proof int x slot q refl)

-- Even two locals at the same type and two proofs at exactly the
-- same index must retain their own positions.
module Repeated where
  y = local 1
  w = local 3
  ii = id-type ∙ int ∙ y ∙ y
  env = int ∷ int ∷ ii ∷ ii ∷ []
  module Other = Direct env 1 recall (args [] (w ∷ [])) miss using (module Kernel)
  module OtherValue = Other.Kernel refl using (term; reduces; outcomes; observation)
  other-normal : Match.Exact OtherValue.outcomes OtherValue.observation
  other-normal = Match.exact OtherValue.outcomes OtherValue.observation
  keeps-y : K._≃_ OtherValue.term (value int y)
  keeps-y = OtherValue.reduces
  module Last = Compare env 2 forward (args [] (y ∷ w ∷ [])) w using (module Kernel)
  module LastProof = Last.Kernel refl using (term; reflexivity; outcomes; observation)
  last-normal : Match.Exact LastProof.outcomes LastProof.observation
  last-normal = Match.exact LastProof.outcomes LastProof.observation
  keeps-w : K.Tm Δ (K.Id LastProof.term (proof int y w))
  keeps-w = LastProof.reflexivity

  -- The same proof type is not enough for refl(v) to prove
  -- forward(x, w) ~= v.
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
  open ForContext env using (module B)
  given = args (hit bool ∷ miss ∷ []) (x ∷ q ∷ [])
  module Square = Side env 0 build given 1 (list ∙ bool) (list ∙ int) guard using (ends; n; inputs; verified; passes; verdict)
  module Cut = ForCall.Wall.Recheck (infer env) B.decode build B.schema (λ _ _ → yes refl) Square.ends
    given nat? Square.n guard (Square.passes Square.verdict (fst (Square.verified refl))) {Y = ⊥}
    nat? (λ _ → var 0) (λ ())
    using (sufficient; rechecked; module Accepted)
  fresh = Cut.sufficient (λ ())
  rerun = Cut.rechecked fresh
  module Again = Cut.Accepted fresh using (commutes; fresh)
  open Again public using (commutes)
  surviving : Square.inputs (fst Again.fresh) ≡ bool ∷ bool ∷ []
  surviving = refl
