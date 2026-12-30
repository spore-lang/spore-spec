{-# OPTIONS --safe --without-K --two-level #-}

-- The cover, including the vacuous-wall branch, is the same one
-- used by single calls. The datum at each point is now the derivation
-- of an entire expression, including its hidden arguments.
module Cartesian.ExpressionFaces where

open import Cartesian.ExpressionReplay public
open import Cartesian.ExpressionKernel using (Frame; module InFrame)
open import Cartesian.CallDefinitions using (module Shape; module Compile)
open import Agda.Primitive using (SSet)
import Cartesian.ExpressionCore as Core
open import Evidence.Decision using (nat?)
open import Cartesian.Faces using (Dim; Holds) renaming (_·_ to _∙ᵈ_)
open import Cartesian.Cover ℕ nat? using (Clause)
open import Cartesian.Guard using (tests; arrange)
open import Cartesian.Clauses {ℕ} nat? using (formula; expand)
open import Inference.Rule using (Rule; check; coherent; Valid) renaming (result to output)
import Cartesian.FibreCheck as Fibre
import Inference.Conversion as C
import Inference.Decoration as D
import Syntax as K

private
  variable
    V W : Set

  -- Synthesis in an empty cover only consults a hint if needed.
  mask : Written → List (Choice Code)
  mask omitted = []
  mask (hole ws) = miss ∷ mask ws
  mask (supply _ ws) = hit type ∷ mask ws

  invert : Bool → Bool
  invert true = false
  invert false = true

  needs : Expr → Bool
  needs (collection _) = true
  needs (apply _ {p} _ ws _) = invert (closed (mask ws) (result (signature p)))
  needs _ = false

data Rows : Set where
  wall : ℕ → Code → Code → List (Clause × Tree) → Rows

record WallSource : SSet where
  constructor boundary
  field
    env : Scope
    e : Expr
    i : ℕ
    l r : Code
    φ : Face ℕ

module Side (source-wall : WallSource) where
  private
    open WallSource source-wall
    Γ = Scope.context env
  open InScope env
  ends : ⊤ → Bool → Code
  ends _ false = l
  ends _ true = r
  module F = Fibre codes (λ _ _ → yes refl) ends
  n : F.Expected (ℕ +ᵈ ⊥)
  n = F.project tt (var (bound i))
  at-goal : Code → Rule Result
  at-goal t = derive e (expecting (hit t))
  module Local = F.Local id id (λ t → yes (t , refl))
    (Valid ∘ at-goal) (λ t → coherent (at-goal t)) (λ t → check (at-goal t))

  private
    advice-for : Bool → F.Expected V → Hint ν₀
    advice-for true (F.atom t) = expecting (hit t)
    advice-for _ _ = synth

    scope-check : F.Expected V → Rule Result
    scope-check p = derive e (advice-for (needs e) p)

  module Cases = Local.Cases (Valid ∘ scope-check) (λ p → check (scope-check p))
  module Cover = Cases.Check nat? n
  module Verdict = Cover.Run φ

  Point = Σ Code (Valid ∘ at-goal)
  at-point : ∀ {n : F.Expected V} → Local.Checks n → Point
  at-point (t , d , _) = t , d

  observe : Point → Result
  observe (t , d) = output (at-goal t) d

  point-typed : ∀ p → ty (observe p) ≡ fst p
  point-typed (t , d) = typed e (D.literal t) d

  -- The whole raw tree is preserved. The function below extracts it
  -- from a run, without assuming a derivation for each row in advance.
  rows : ∀ cs → Cover.Each cs → List (Clause × Tree)
  rows [] _ = []
  rows (c ∷ cs) (d , ds) =
    (tests (arrange c) , raw (observe (at-point d))) ∷ rows cs ds

  Proof = Cover.Accepted Verdict.cs
  read : Proof → Rows
  read d = wall i l r (rows Verdict.cs (fst d))

  private
    decide : Verdict.Result → Dec Proof
    decide (inl h) = yes h
    decide (inr bad) = no (Cover.rejects bad)

  terms : Rows → List Tree
  terms (wall _ _ _ xs) = map snd xs

  private
    all : ∀ cs (ds : Cover.Each cs) →
      D.Every {Entry ν₀} (map snd (rows cs ds))
    all [] _ = tt
    all (_ ∷ cs) (d , ds) = D.proof (expression (observe (at-point d))) , all cs ds

  guards : Rows → List Clause
  guards (wall _ _ _ xs) = map fst xs

  -- Recover the guard and typing derivation at the very same
  -- position in the observed image. Different walls may carry
  -- identical terms, so searching by a normal form would not suffice.
  record Row (cs keys : List Clause) (j : ℕ) (t : Tree) : Set where
    constructor row
    field
      clause : Clause
      position : lookup j cs ≡ hit clause
      checked-at : Cover.AtClause clause
      guard : lookup j keys ≡ hit (tests (arrange clause))
      exact : raw (observe (at-point checked-at)) ≡ t

    term = observe (at-point checked-at)
    has-type : ty term ≡ fst checked-at
    has-type = point-typed (at-point checked-at)
    converts : C._≈_ t (C.embed (value term))
    converts = subst (λ x → C._≈_ x (C.embed (value term))) exact (reduces term)

  private
    locate : ∀ cs (ds : Cover.Each cs) j {t} →
      lookup j (map snd (rows cs ds)) ≡ hit t → Row cs (map fst (rows cs ds)) j t
    locate [] _ _ ()
    locate (c ∷ cs) (d , ds) zero h = row c refl d refl (inj h)
    locate (c ∷ cs) (d , ds) (suc j) h with locate cs ds j h
    ... | row a p r q e = row a p r q e

  Covered : Rows → Set
  Covered w = ∀ j {t} → lookup j (terms w) ≡ hit t → Row Verdict.cs (guards w) j t

  open Replay env read (decide Verdict.result) terms Covered (λ d → all Verdict.cs (fst d)) public

  certificate : Certificate
  certificate = certify (λ d → locate Verdict.cs (fst d))

  -- Locate the row used by an arbitrary point, including after
  -- restriction changes which disjunct holds.
  private
    selected : ∀ cs (ds : Cover.Each cs) (α : Cover.Xs → Dim V)
      (h : Holds (formula cs) (α ∘ bound)) →
      Σ ℕ λ j → lookup j (map snd (rows cs ds)) ≡
        hit (raw (observe (at-point (Cover.choose cs ds α h))))
    selected [] _ _ ()
    selected (_ ∷ _) (_ , _) _ (inl _) = 0 , refl
    selected (_ ∷ cs) (_ , ds) α (inr h) =
      let j , e = selected cs ds α h in suc j , e

  module Kernel {g} {Δ : K.Ctx g} (frame : Frame Γ Δ) {obs} (cert : Accepted obs) where
    private
      steps = fst (fst (Conclusion.success cert))
      agrees = snd (Conclusion.success cert)
      open Frame frame
      open Compile ν T val prf using (index-of)
      open Core.Complete.InContext (Conclusion.compiled cert) frame using (at-root; module AtRoot)

    module Given = Cover.Given φ steps
    open Given public using (rerun; consistent)

    at-assignment : ∀ (α : Cover.Xs → Dim V) h →
      Σ ℕ λ j → lookup j (terms (snd obs)) ≡ hit (raw (observe (at-point (Given.derive α h))))
    at-assignment α h =
      let j , m = selected Verdict.cs steps α (expand φ h)
      in j , trans (cong (lookup j ∘ (terms ∘ snd)) (sym agrees)) m

    module AtRow (j : Shape.Address) {t} (loc : lookup (index-of j) (terms (snd obs)) ≡ hit t) where
      open Row (Conclusion.meaning cert (index-of j) loc) public
      open AtRoot j term (trans loc (cong hit (sym exact))) public

    module ComparePoints (p q : Point) (eq : p ≡ q)
        (used : Σ ℕ λ j → lookup j (terms (snd obs)) ≡ hit (raw (observe p))) where
      same-tree : raw (observe p) ≡ raw (observe q)
      same-tree = cong (raw ∘ observe) eq
      conversion : Conversion.Converts (observe p) (observe q)
      conversion = subst (Conversion.Converts (observe p) ∘ observe) eq (C.same , C.same)
      -- A fresh run can reorder or drop rows. Locate its exact term
      -- in the original image via the surviving point, not a shared
      -- ordinal. Both expansions include the inserted subexpressions.
      position = fst used
      module AtPosition (j : Shape.Address) (at-j : index-of j ≡ position) where
        private
          hit-row = trans (cong (λ i → lookup i (terms (snd obs))) at-j) (snd used)
          before = at-root j (observe p) hit-row
          after = at-root j (observe q) (trans hit-row (cong hit same-tree))
        module AtType {k} (a : InFrame.Domain frame k (ty (observe p))) =
          Together.AtType frame (observe p) (observe q) before after conversion a

    module Stable {V W : Set} (α : Cover.Xs → Dim V) (β : V → Dim W) h k =
      ComparePoints (at-point (Given.derive α h)) (at-point (Given.derive (β ∙ᵈ α) k))
        (cong at-point (Given.stable α β h k)) (at-assignment α h)

    -- After identifying or dropping dimensions the new cover can
    -- contain different rows. Compare at points of the restricted face.
    module Recheck {J Y} (dj : (x y : J) → Dec (x ≡ y)) (δ : ℕ → Dim J) (ρ : ⊥ → Dim (J +ᵈ Y)) where
      private
        module Change = Cases.Change nat? dj n φ δ ρ using (ψ; θ)
        module After = Cases.Change.After nat? dj n φ δ ρ using (sound)
        module New = Cases.Change.From nat? dj n φ δ ρ steps
          using (before; agrees; sufficient; necessary; rechecked)
      module Fresh = Cases.Change.From.Fresh nat? dj n φ δ ρ steps using (Pass; result; accept)
      open New public using (sufficient; necessary; rechecked)

      module Accepted (ok′ : Fresh.Pass Fresh.result) where
        private
          fresh = fst (Fresh.accept Fresh.result ok′)
          now = After.sound Change.ψ fresh
        module AtPoint {V : Set} (α : J +ᵈ Y → Dim V) h k =
          ComparePoints (at-point (New.before (α ∙ᵈ Change.θ) k)) (at-point (now α h))
            (sym (cong at-point (New.agrees fresh α h k))) (at-assignment (α ∙ᵈ Change.θ) k)
