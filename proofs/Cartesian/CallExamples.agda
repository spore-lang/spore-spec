{-# OPTIONS --safe --without-K --two-level #-}

-- static/accept/dependent-implicit-call.sp, including the complete
-- implicit vector and the local keys retained in the call.
module Cartesian.CallExamples where

open import Cartesian.CallReplay
open import Cartesian.CallDefinitions
open import Cartesian.Faces using (end)
open import Evidence.Decision using (nat?)
open import Cartesian.CallKernel nat? using (module ForCall)
open import Arithmetic.Integer using (ℤ)
import Syntax as K
import Model as M

x q : Code
x = local 0
q = local 1
index = λ a → id-type ∙ a ∙ x ∙ x
Γ = int ∷ index int ∷ []
rhs = args [] (x ∷ q ∷ [])
both = join (at 0 false) (at 0 true)

module Line = Side Γ 0 build rhs 0 (list ∙ int) (list ∙ bool) both using (replay; n; ends; verified; passes; verdict)
built : Code → Call
built t = invoke 0 (int ∷ t ∷ []) (x ∷ q ∷ [])
  (type ∷ type ∷ int ∷ index int ∷ []) (list ∙ t) (hit (nil t))
observed : Line.replay ≡ hit (Γ , boundary 0 (list ∙ int) (list ∙ bool)
  ((((0 , false) ∷ []) , built int) ∷
   (((0 , true) ∷ []) , built bool) ∷ []))
observed = refl

module Recall = Direct Γ 1 recall (args [] (q ∷ [])) miss using (replay; verified)
recalled = invoke 1 (int ∷ x ∷ []) (q ∷ []) (type ∷ int ∷ index int ∷ []) int (hit (named x))
inferred : Recall.replay ≡ hit (Γ , returned recalled int)
inferred = refl
module Same = Compare Γ 1 recall (args [] (q ∷ [])) x using (replay)
same : Same.replay ≡ hit (Γ , assertion recalled int x)
same = refl
module Different = Compare (int ∷ int ∷ index int ∷ []) 0 recall
  (args [] (local 2 ∷ [])) (local 1) using (impossible)
distinct = Different.impossible refl

module Explicit = Direct Γ 1 recall (args (miss ∷ hit x ∷ []) (q ∷ [])) miss using (replay)
supplied : Explicit.replay ≡ Recall.replay
supplied = refl
module Indexed = Direct Γ 2 forward rhs miss using (replay; verified)
indexed : Indexed.replay ≡ hit (Γ , returned
  (invoke 2 (int ∷ []) (x ∷ q ∷ []) (type ∷ int ∷ index int ∷ []) (index int) (hit (named q))) (index int))
indexed = refl
module Nested = Direct Γ 0 build (args (miss ∷ hit (list ∙ bool) ∷ []) (x ∷ q ∷ []))
  (hit (list ∙ (list ∙ bool))) using (replay)
nested : Nested.replay ≡ hit (Γ , returned (built (list ∙ bool)) (list ∙ (list ∙ bool)))
nested = refl

-- No result hint and no ordinary operand. x : Int is the sole
-- source for the earlier placeholder A.
module FromInput = Direct (int ∷ []) 3 pick (args (miss ∷ hit x ∷ []) []) miss using (replay)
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

-- x and q are the only term variables in these callers. Restrict
-- generic type inputs to the small codes accepted by CallReplay.infer.
module Locals (n : ℕ) where
  env = ref n ∷ index (ref n) ∷ []

  only : ∀ {v} (o : Origin v) u → hit type ≡ infer env u →
    hit u ≡ classifier env o → (u ≡ ref n) × (v ≡ x)
  only (bound-at 0) u k h = inj h , refl
  only (bound-at 1) u k h = abort (subst Witness (trans k (cong (infer env) (inj h))) tt)
  only (bound-at (suc (suc _))) u k ()
  only small u k h = abort (subst Witness (trans k (cong (infer env) (inj h))) tt)
  only unknown u k ()

  only-proof : ∀ {w} (o : Origin w) u v → hit (id-type ∙ u ∙ v ∙ v) ≡ classifier env o → w ≡ q
  only-proof (bound-at 0) _ _ ()
  only-proof (bound-at 1) _ _ _ = refl
  only-proof (bound-at (suc (suc _))) _ _ ()
  only-proof small _ _ ()
  only-proof unknown _ _ ()

Carrier : Code → Set
Carrier (ref 1) = ℤ
Carrier (ref 2) = Bool
Carrier (ref 3 ∙ a) = List (Carrier a)
Carrier _ = ⊥

-- A term and its arbitrary Id witness, both open. Only B needs a
-- decoder for types without a corresponding value in this context.
module Caller (n : ℕ) (X : K.Ty K.ε lzero) where
  open Locals n public
  open K using (_▻_; _[_]; _⟨_⟩; wk; top)
  Δ = K.ε ▻ X ▻ K.Id top top
  A : K.Ty Δ lzero
  A = X [ wk ] [ wk ]

  first : K.Tm Δ A
  first = top ⟨ wk ⟩
  second : K.Tm Δ (K.Id first first)
  second = K.cast (K.sub-Id wk) top

  private
    read : ∀ {u v} → (u ≡ ref n) × (v ≡ x) → K.Tm Δ A
    read _ = first

    evidence : ∀ {w} → w ≡ q → K.Tm Δ (K.Id first first)
    evidence _ = second

  module D = Definitions (infer env) (λ _ → A)
    (λ u k v h → read (only (origin env v) u k h))
    (λ u _ v _ w e → evidence (only-proof (origin env w) u v e))
  module B = D.Build (λ t → K.payload (Carrier t))

module Open where
  open Caller 1 K.Int using (Δ; first; second; module D; module B)
  module Checked = ForCall.Wall (infer Γ) B.decode build B.schema (λ _ _ → yes refl) Line.ends rhs
    nat? Line.n both (Line.passes Line.verdict (fst (Line.verified observed)))
    using (stable; typed)
  open Checked public using (stable)

  module Left = B.Compiled (Checked.typed (λ _ → end {⊥} false) (inl refl))
  module Right = B.Compiled (Checked.typed (λ _ → end {⊥} true) (inr refl))
  left : K.Tm Δ (K.List (K.payload ℤ))
  left = Left.term
  right : K.Tm Δ (K.List (K.payload Bool))
  right = Right.term
  left-value : ∀ γ → M.sound left γ ≡ []
  left-value = Left.preserves K.ident
  right-value : ∀ γ → M.sound right γ ≡ []
  right-value = Right.preserves K.ident

  d = fst (Recall.verified inferred)
  module Recovered = D.Recall.Compiled (D.Recall.synth (args [] (q ∷ [])) miss d)
  returns-input : K._≃_ Recovered.term first
  returns-input = Recovered.reduces
  recall-value : K.Tm Δ (K.Id Recovered.term first)
  recall-value = Recovered.reflexivity

  module Forwarded = D.Forward.Compiled (D.Forward.synth rhs miss (fst (Indexed.verified indexed)))
  returns-evidence : K._≃_ Forwarded.term second
  returns-evidence = Forwarded.reduces
  forward-proof : K.Tm Δ (K.Id Forwarded.term second)
  forward-proof = Forwarded.reflexivity

  carried : ∀ (z : ℤ) (p : z ≡ z) → M.sound Forwarded.term ((tt , z) , p) ≡ p
  carried z p = Forwarded.preserves K.ident ((tt , z) , p)

-- Compare fresh inference after identifying the axes. Only the second
-- original clause survives. A coordinate not mentioned by the faces
-- can remain free.
module Diagonal where
  guard = join (meet (at 1 true) (at 0 false))
    (meet (meet (at 0 false) (at 1 false)) (at 0 false))
  open Caller 2 K.Bool using (env; module B)
  given = args (hit bool ∷ miss ∷ []) (x ∷ q ∷ [])
  module Square = Side env 0 build given 1 (list ∙ bool) (list ∙ int) guard using (ends; n; inputs)
  module Cut = ForCall.Wall.Recheck (infer env) B.decode build B.schema (λ _ _ → yes refl) Square.ends
    given nat? Square.n guard tt {Y = ⊥} nat? (λ _ → var 0) (λ ())
    using (sufficient; rechecked; module Accepted)
  fresh = Cut.sufficient (λ ())
  rerun = Cut.rechecked fresh
  module Again = Cut.Accepted fresh using (commutes; fresh)
  open Again public using (commutes)
  surviving : Square.inputs (fst Again.fresh) ≡ bool ∷ bool ∷ []
  surviving = refl
