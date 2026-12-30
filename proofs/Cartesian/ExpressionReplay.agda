{-# OPTIONS --safe --without-K --two-level #-}

-- Source-directed queries and elimination of their successful and
-- failed results. No observed tree is an input to type inference.
module Cartesian.ExpressionReplay where

open import Cartesian.ExpressionScope public hiding (module Direct; module Compare; module Side)
open import Cartesian.ExpressionKernel using (Frame; module InFrame)
open import Inference.Rule using (Rule; Valid; check; equal; pure; _>>=_)
  renaming (result to output)
open import Agda.Primitive using (SSet)
open import Cartesian.CallDefinitions using (module Shape)
import Cartesian.ExpressionCore as Core
import Inference.Conversion as C
import Inference.Decoration as D
import Cartesian.ExpressionTrace as T
import Model as M
import Syntax as K
import Kernel.Spine as S

private
  variable
    ν : Types
    X : Set

-- Decide conversion of arbitrary checked terms, separately testing
-- classifiers. Equality of classifiers alone says nothing about two
-- proofs at the same pair of endpoints.
module Conversion {ν} (l r : Checked ν) where
  module Class = C.Compare {D.form (annotation l)} {D.form (annotation r)} (D.reads (annotation l)) (D.reads (annotation r))
  module Term = C.Compare {raw l} {raw r} (normalizes l) (normalizes r)

  Converts = C._≈_ (D.form (annotation l)) (D.form (annotation r)) × C._≈_ (raw l) (raw r)
  test = equal codes (ty l) (ty r) >>= λ _ → equal codes (value l) (value r)

  sound : Valid test → Converts
  sound (p , q) = Class.complete p , Term.complete q

  complete : Converts → Valid test
  complete (p , q) = Class.reflects p , Term.reflects q

  decide : Dec Converts
  decide with check test
  ... | yes d = yes (sound d)
  ... | no bad = no (bad ∘ complete)

  -- This includes substitution by non-normal expressions.
  module Under (σ : ℕ → Tree) (h : σ 0 ≡ name 0) where
    open C.Substitute σ h using (act) renaming (stable to change)
    stable : Valid test → C._≈_ (act (D.form (annotation l))) (act (D.form (annotation r))) ×
      C._≈_ (act (raw l)) (act (raw r))
    stable d = change (fst (sound d)) , change (snd (sound d))

-- Terms and codes for types use the same rule at arbitrary levels.
-- All three expansions can carry different unreduced arguments.
module Common {g i} {Δ : K.Ctx g} {A : K.Ty Δ i} {v : K.Tm Δ A}
    (l r : S.Expansion v) where
  left-term = S.expression l
  right-term = S.expression r

  same : K._≃_ left-term right-term
  same = K.then-eq (S.contracts l) (K.reverse (S.contracts r))

  commutes : ∀ {k} {Ω : K.Ctx k} (σ : K.Sub Ω Δ) (γ : M.Env Ω) →
    M.sound (K._⟨_⟩ left-term σ) γ ≡ M.sound (K._⟨_⟩ right-term σ) γ
  commutes σ γ = cong (λ (f : (ρ : M.Env Δ) → M.interpret A ρ) → f (M.substitute σ γ))
    (M.computation same)

  module Witness (w : S.Expansion v) where
    witness-term = S.expression w

    proof : K.Tm Δ (K.Id left-term right-term)
    proof = K.cast (K.Id-cong
      (K.then-eq (S.contracts w) (K.reverse (S.contracts l)))
      (K.then-eq (S.contracts w) (K.reverse (S.contracts r)))) (K.refl witness-term)

    after : ∀ {k} {Ω : K.Ctx k} (σ : K.Sub Ω Δ) (γ : M.Env Ω) →
      M.sound (K._⟨_⟩ left-term σ) γ ≡ M.sound (K._⟨_⟩ right-term σ) γ
    after σ γ = M.sound (K._⟨_⟩ proof σ) γ

-- Realize a positive decision at an arbitrary pair of derivations.
-- Both expansions end at one and the same slot. This works even
-- when the right derivation used a different contextual hint.
module Together {Γ g} {Δ : K.Ctx g} (frame : Frame Γ Δ)
    (x y : Checked (types Γ)) (rx : InFrame.Render frame (value x))
    (ry : InFrame.Render frame (value y)) (c : Conversion.Converts x y) where
  open InFrame frame
  private
    l = rx refl
    r = ry (sym (Conversion.Term.reflects x y (snd c)))
  module AtType {k} (a : Domain k (ty x)) where
    right = as-term r a (sym (classified x))
    open Common (as-term l a (sym (classified x))) right public

  module AsType (e : ty x ≡ type) where
    private
      valid = trans (cong hit (sym e)) (sym (classified x))
      lhs = as-type l valid
      rhs = as-type r valid
    converts : K._≈_ (S.TypeExpansion.formation lhs) (S.TypeExpansion.formation rhs)
    converts = K.chain (S.TypeExpansion.converts lhs) (K.rev (S.TypeExpansion.converts rhs))
    right = S.TypeExpansion.as-code rhs
    open Common (S.TypeExpansion.as-code lhs) right public

-- A result annotation is an expression checked by the same rules
-- as an explicit type argument, including nested Id and List indices.
data Goal : SSet where
  unannotated small-universe : Goal
  annotated : Expr → Goal

private
  read-hint : Hint ν → Choice Tree
  read-hint (hint miss _) = miss
  read-hint (hint (hit _) u) = hit (D.form u)

  expected : ∀ env → Goal → Rule (Hint (types (Scope.context env)))
  expected env unannotated = pure synth
  expected env small-universe = pure (expecting (hit type))
  expected env (annotated a) = InScope.derive env a (expecting (hit type)) >>= λ u →
    pure (by (expression u))

data Report : Set where
  returns-tree : Choice Tree → Tree → Tree → Report
  proves : Tree → Tree → Tree → Tree → Tree → Report
  comparison : Tree → Tree → Tree → Tree → Bool → Report

-- Interpret the judgement on the externally observed terms. In
-- particular a negative comparison refutes the declarative relation.
Decides : Bool → Set → Set
Decides true A = A
Decides false A = ¬ A

Meaning : Report → Set
Meaning (returns-tree miss _ _) = ⊤
Meaning (returns-tree (hit u) t _) = C._≈_ t u
Meaning (proves u x y v z) = C._≈_ (name 4 · v · z · z) (name 4 · u · x · y)
Meaning (comparison t x u y b) = Decides b (C._≈_ t u × C._≈_ x y)

private
  hint-terms : Choice Tree → List Tree
  hint-terms miss = []
  hint-terms (hit t) = t ∷ []

  hint-proof : (w : Hint ν) → D.Every {Entry ν} (hint-terms (read-hint w))
  hint-proof (hint miss _) = tt
  hint-proof (hint (hit _) t) = D.proof t , tt

roots : Report → List Tree
roots (returns-tree w t a) = a ∷ t ∷ hint-terms w
roots (proves u x y v z) = x ∷ y ∷ z ∷ u ∷ v ∷ []
roots (comparison t x u y _) = x ∷ y ∷ t ∷ u ∷ []

-- When a call has been replaced by its result, printing the failed
-- equality would expand all the unapplied derivations inside delta.
-- Compare the constructor sequence first, then the complete data.
-- The second projection recovers ordinary equality without trusting
-- the sequence to distinguish expressions.
private
  data Mark : Set where
    reference rigid-application transparent-application end-of-stack : Mark

  mutual
    outline : Tree → List Mark → List Mark
    outline (name _) acc = reference ∷ acc
    outline (l · r) acc = rigid-application ∷ outline l (outline r acc)
    outline (delta _ _ t xs) acc = transparent-application ∷ outline t (outlines xs acc)

    outlines : List Tree → List Mark → List Mark
    outlines [] acc = end-of-stack ∷ acc
    outlines (t ∷ ts) acc = outline t (outlines ts acc)

SameImage : ∀ {A : Set} → (A → List Tree) → A → A → Set
SameImage trees x y = (outlines (trees x) [] , x) ≡ (outlines (trees y) [] , y)

-- Store the actual derivation and its agreement with the observation.
-- Consumers can inspect it without evaluating the entire decision
-- procedure again. A wall and a term use exactly the same certificate.
record Conclusion (env : Scope) {A O : Set} (read : A → O)
    (terms : O → List Tree) (Claim : O → Set) (o : List Code × O) : SSet where
  constructor conclusion
  private Γ = Scope.context env
  field
    success : Σ A λ d → (Γ , read d) ≡ o
    compiled : Core.Complete Γ (terms (snd o))
    meaning : Claim (snd o)

module Replay {O : Set} (env : Scope) {A : Set} (read : A → O) (test : Dec A)
    (terms : O → List Tree) (Claim : O → Set)
    (all : ∀ x → D.Every {Entry (types (Scope.context env))} (terms (read x))) where
  private Γ = Scope.context env
  open Inspect Γ read test public
  Accepted = Conclusion env read terms Claim
  private
    forest : Choice (List Code × O) → List Tree
    forest miss = []
    forest (hit o) = terms (snd o)

  Certificate : SSet
  Certificate = ∀ {o} → SameImage forest replay (hit o) → ⦃ _ : Core.Stack (terms (snd o)) ⦄ →
    Context.Typed [] Γ → Accepted o

  certify : (∀ d → Claim (read d)) → Certificate
  certify p ok ⦃ s ⦄ valid =
    let d , e = verified (cong snd ok)
        ds = subst (D.Every {Entry (types Γ)}) (cong (terms ∘ snd) e) (all d)
    in conclusion (d , e) (Core.checked-layout (T.trace ds) ⦃ s ⦄ valid)
      (subst (Claim ∘ snd) e (p d))

module Run (env : Scope) (r : Rule X) (observe : X → Report)
    (all : ∀ x → D.Every {Entry (types (Scope.context env))} (roots (observe x))) where
  Proof = Valid r
  read : Proof → Report
  read d = observe (output r d)
  open Replay env read (check r) roots Meaning (λ d → all (output r d)) public

module Direct (env : Scope) (e : Expr) (goal₀ : Goal) where
  private Γ = Scope.context env
  open InScope env
  want = expected env goal₀
  run = want >>= λ w → derive e w >>= λ t → pure (w , t)
  open Run env run (λ { (w , t) → returns-tree (read-hint w) (D.form (annotation t)) (raw t) })
    (λ { (w , t) → D.proof (expression t) , D.proof (annotation t) , hint-proof w }) public

  private
    correct : ∀ w (d : Valid (derive e w)) →
      let v = output (derive e w) d
      in Meaning (returns-tree (read-hint w) (D.form (annotation v)) (raw v))
    correct (hint miss _) d = tt
    correct (hint (hit _) t) d = preserves-type e t d

  certificate : Certificate
  certificate ok = certify (λ d → correct (output want (fst d)) (fst (snd d))) ok

  module Kernel {g} {Δ : K.Ctx g} (frame : Frame Γ Δ) {obs} (h : Accepted obs) where
    private
      d = Conclusion.success h
      v = snd (output run (fst d))
      eq : lookup 0 (roots (snd obs)) ≡ hit (raw v)
      eq = cong (lookup 0 ∘ (roots ∘ snd)) (sym (snd d))
    open Core.Complete.InContext.AtRoot (Conclusion.compiled h) frame Shape.here v eq public

-- A comparison is also observable in isolation, including a genuine
-- negative result between two successful derivations.
module Pair (env : Scope) (e f : Expr) where
  private Γ = Scope.context env
  open InScope env
  private
    answer : ∀ {A : Set} → Dec A → Bool
    answer (yes _) = true
    answer (no _) = false

    resolve : ∀ {A : Set} (d : Dec A) → Decides (answer d) A
    resolve (yes p) = p
    resolve (no bad) = bad

  run = derive e synth >>= λ x → derive f synth >>= λ y → pure (x , y)
  open Run env run (λ { (x , y) →
    comparison (D.form (annotation x)) (raw x) (D.form (annotation y)) (raw y)
      (answer (Conversion.decide x y)) })
    (λ { (x , y) → D.proof (expression x) , D.proof (expression y) ,
      D.proof (annotation x) , D.proof (annotation y) , tt }) public

  certificate : Certificate
  certificate ok = certify (λ d →
    let x , y = output run d in resolve (Conversion.decide x y)) ok

  module Kernel {g} {Δ : K.Ctx g} (frame : Frame Γ Δ) {obs} (h : Accepted obs) where
    private
      d = Conclusion.success h
      open Core.Complete.InContext (Conclusion.compiled h) frame
      open Shape using (here; up)
      matches = cong (roots ∘ snd) (sym (snd d))
    x = fst (output run (fst d))
    y = snd (output run (fst d))
    verdict = answer (Conversion.decide x y)
    correct : Decides verdict (Conversion.Converts x y)
    correct = resolve (Conversion.decide x y)

    module Positive (eq : verdict ≡ true) where
      private
        rx = at-root here x (cong (lookup 0) matches)
        ry = at-root (up here) y (cong (lookup 1) matches)
        relation : Conversion.Converts x y
        relation = subst (λ b → Decides b (Conversion.Converts x y)) eq correct
      open Together frame x y rx ry relation public using (module AtType; module AsType)

-- Three distinct input trees. Only a literal needs the carrier of
-- the expected identity as guidance for the argument of refl.
module Compare (env : Scope) (e f z : Expr) where
  private Γ = Scope.context env
  open InScope env
  private
    test : Result × Result → Result → Rule (Result × Result × Result)
    test (x , y) t = Conversion.test t x >>= λ _ → Conversion.test t y >>= λ _ → pure (x , y , t)

    observe : Result × Result × Result → Report
    observe (x , y , t) =
      let u = annotation x
      in proves (D.form u) (raw x) (raw y) (D.form u) (raw t)

  run = endpoints e f >>= λ pair → derive z (witness-goal z (by (annotation (fst pair)))) >>= test pair
  open Run env run observe (λ { (x , y , t) →
    D.proof (expression x) , D.proof (expression y) , D.proof (expression t) ,
    D.proof (annotation x) , D.proof (annotation x) , tt }) public

  module Evidence (d : Proof) where
    left = fst (fst d)
    x = output (derive e synth) left
    right = fst (snd (fst d))
    y = output (derive f (by (annotation x))) right
    middle = fst (snd d)
    t = output (derive z (witness-goal z (by (annotation x)))) middle
    l = fst (snd (snd d))
    r = fst (snd (snd (snd d)))
    to-left : Conversion.Converts t x
    to-left = Conversion.sound t x l
    to-right : Conversion.Converts t y
    to-right = Conversion.sound t y r
    converts : Conversion.Converts x y
    converts = C.chain (C.reverse (fst to-left)) (fst to-right) ,
      C.chain (C.reverse (snd to-left)) (snd to-right)

    correct : Meaning (read d)
    correct = C.rigid (C.rigid C.same (snd to-left)) (snd to-right)

  certificate : Certificate
  certificate ok = certify Evidence.correct ok

  module Kernel {g} {Δ : K.Ctx g} (frame : Frame Γ Δ) {obs} (h : Accepted obs) where
    open InFrame frame
    private d = Conclusion.success h
    open Evidence (fst d) public

    private
      open Core.Complete.InContext (Conclusion.compiled h) frame
      open Shape using (here; up)
      matches : roots (snd obs) ≡ roots (read (fst d))
      matches = cong (roots ∘ snd) (sym (snd d))
      rx = at-root here x (cong (lookup 0) matches)
      ry = at-root (up here) y (cong (lookup 1) matches)
      rt = at-root (up (up here)) t (cong (lookup 2) matches)

      to-argument : Conversion.Converts x t
      to-argument = C.reverse (fst to-left) , C.reverse (snd to-left)
      module Ends = Together frame x y rx ry converts
      module Argument = Together frame x t rx rt to-argument

    module AtType {k} (a : Domain k (ty x)) where
      open Ends.AtType a public using (left-term; right-term; same; commutes)
      open Ends.AtType.Witness a (Argument.AtType.right a) public

    module AsType (e : ty x ≡ type) where
      open Ends.AsType e public using (left-term; right-term; same; commutes)
      open Ends.AsType.Witness e (Argument.AsType.right e) public
