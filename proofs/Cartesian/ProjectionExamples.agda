{-# OPTIONS --safe --without-K --two-level #-}

module Cartesian.ProjectionExamples where

open import Foundation
open import Cartesian.Faces using (Dim; var; end; const; join; meet; at; _+ᵈ_; bound; free; _·_; project; Holds)
open import Cartesian.Decision using (Decide; block; under; holds?)
open import Cartesian.SideExamples using (symbols; bit)
open import Cartesian.SideTerms using (module Syntax)
open import Cartesian.BoundaryTerms using (Heads; module Terms)
open import Cartesian.Uniform using (World; world; Names; _⇒_; ren)
import Cartesian.Reachable as Reachable
import Cartesian.Clauses as Clauses
open import Cartesian.BoundaryRules using (module Source)
import Cartesian.Projection as Projection
import Cartesian.BoundaryView as Views
import Cartesian.CanonicalExtension as Canonical
import Cartesian.BoundaryModel as Model
import Cartesian.Extension as E
open import PathRules using (Rules)

unit? : Decide ⊤
unit? _ _ = yes refl

heads : Heads symbols tt
Heads.Dependent heads = ⊥
Heads.Fixed heads = ⊤
Heads.input heads _ = tt
Heads.index heads _ = false
Heads.dep? heads ()
Heads.fixed? heads = unit?

open Syntax symbols using (atom; neutral)

-- An arbitrary Ext can contain two *different* proofs of the
-- same total boundary. Equality of all projections is insufficient
-- for that representation. The canonical reading handles this case.
module Duplicate (M : Rules) (loop : Bool ≡ Bool) (flip : cast loop true ≡ false) where
  open Source heads ⊤ ⊥
  a : TypeIndex
  a = atom false
  b : Term
  b = inr tt , a
  w : Rows (join (const true) (const true))
  w = more (entry b) (entry b)
  open AtType a using (Well; module Checker)
  ok : Well w
  ok = Checker.Result.sound (under (λ ())) w tt

  open Model.Over.Block heads unit? (λ _ → Set) (λ _ → Bool) a w ok using (walls; module Evaluate)
  record-at : Bool ≡ Bool → E.Ext walls
  E.apply (record-at l) _ _ = Bool
  E.boundary (record-at l) _ _ _ (inl _) = refl
  E.boundary (record-at l) _ _ _ (inr _) = l
  lookup : Bool → E.Ext walls
  lookup false = record-at refl
  lookup true = record-at loop
  open Evaluate Bool lookup using (meaning; variable₀; module Project)
  open Canonical.For M heads unit? (λ _ → Set) (λ _ → Bool) a w ok lookup
    using (canonical; converts)
  x = variable₀ false
  y = variable₀ true

  turn : E.Ext walls → Bool ≡ Bool
  turn t = trans (sym (E.boundary t tt (λ ()) var (inl tt))) (E.boundary t tt (λ ()) var (inr tt))

  different : ¬ (meaning x ≡ meaning y)
  different h = absurd (trans (cong (λ t → cast (turn t) true) h) flip)
    where
      absurd : true ≡ false → ⊥
      absurd ()

  identical : canonical x ≡ canonical y
  identical = converts x y refl

-- Two different residual expressions can agree on a corner:
-- i=0 => f(p@j), j=0 => f(q@i). Start on the second wall.
-- After i becomes 0, the first wall wins and returns f(a).
module Corner where
  I = ⊤ +ᵈ ⊤
  i j : I
  i = bound tt
  j = free tt
  open Source heads I ⊤
  a : TypeIndex
  a = atom false
  r s : Term
  r = inr tt , neutral false (bound j)
  s = inr tt , neutral true (bound i)
  φ = join (at i false) (at j false)
  w : Rows φ
  w = more (entry r) (entry s)
  dx = block (under unit?) unit?
  open AtType a using (Well; module Checker)
  ok : Well w
  ok = Checker.Result.sound dx w tt
  open Projection.Over heads a w ok ⊤ using (variable₀; alias; eta; whnf; module Later; module Against)
  p = alias (eta (variable₀ tt))
  ρ : ⊤ → Dim ⊤
  ρ = var
  σ : I → Dim ⊤
  σ (bound _) = var tt
  σ (free _) = end false
  τ : ⊤ → Dim ⊤
  τ _ = end false

  before : whnf p ρ σ ≡ inr (inr tt , neutral true tt)
  before = refl
  after : whnf p (τ · ρ) (τ · σ) ≡ inr (inr tt , atom false)
  after = refl
  first-now : holds? φ (τ · σ) ≡ yes (inl refl)
  first-now = refl
  same-result : Later.resume τ ρ σ (whnf p ρ σ) ≡ inr (inr tt , atom false)
  same-result = trans (Later.stable τ ρ σ p) after

  -- At a concrete prefix the outward type forgets i=0. The
  -- application of the stored projection must still compute.
  left : I → Dim ⊤
  left (bound _) = end false
  left (free _) = var tt
  hidden : ¬ Holds (project φ) var
  hidden (inr ())
  retained : whnf p ρ left ≡ inr (inr tt , neutral false tt)
  retained = refl

  other : Term
  other = inr tt , neutral true (bound j)
  target : Rows (at i false)
  target = entry other
  incompatible : Rows (join (at i false) (at i false))
  incompatible = more (entry r) target
  -- Every endpoint check on j succeeds. Fresh comparison fails.
  fails : ¬ Well incompatible
  fails = Checker.Result.rejects dx incompatible (λ ())

  module Trial = Against (under unit?) unit? p using (Agrees; Failure; verify)
  -- The target itself is valid. At i=0 we need f(q@j), while the
  -- source exposes f(p@j). They agree at both endpoints of j.
  alone : Well target
  alone = Checker.Result.sound dx target tt
  point : Bool → I → Dim ⊤
  point b (bound _) = end false
  point b (free _) = end b
  corners : ∀ b → whnf p ρ (point b) ≡
    inr (Terms.replace heads (Cartesian.Faces.merge (point b) ρ) other)
  corners false = refl
  corners true = refl
  miss : Trial.Agrees target ⊎ Trial.Failure target → Set
  miss (inl _) = ⊥
  miss (inr (σ , _)) = (σ i ≡ end false) × (σ j ≡ var (bound j))
  witness : miss (Trial.verify target)
  witness = refl , refl

  -- Prune a stronger first clause and discard an inconsistent one.
  module D = Clauses (under unit?) using (clauses)
  redundant = join (meet (at i false) (at j true))
    (join (at i false) (meet (at j false) (at j true)))
  trimmed : D.clauses redundant ≡ ((i , false) ∷ []) ∷ []
  trimmed = refl

-- Corresponds to equality_compares_the_face_union_even_over_a_contractible_carrier
-- and the projection of a Sub value to its Base field.
module ViewsAt (M : Rules) where
  open Source heads ⊤ ⊥
  a : TypeIndex
  a = atom false
  seven : Term
  seven = inr tt , a
  ends = join (at tt false) (at tt true)
  both : Rows ends
  both = entry seven
  reverse : Rows (join (at tt true) (at tt false))
  reverse = more (entry seven) (entry seven)
  all : Rows (const true)
  all = entry seven
  dx : Decide Xs
  dx = under (λ ())
  open AtType a using (Well; module Checker)
  open Checker dx using (module Result)
  ok = Result.sound both tt
  fine = Result.sound reverse tt
  total = Result.sound all tt
  none = Result.sound empty tt

  module Order = Views.View heads a both reverse ok fine unit? (λ ()) using (SameType; same?)
  module Add = Views.View heads a empty all none total unit? (λ ()) using (module UnitAt; module Candidate)
  module Lose = Views.View heads a both empty ok none unit? (λ ()) using (module Map; module Candidate)
  module U = Add.UnitAt M unit?
  private
    accepts : ∀ {P : Set₁} → Dec P → Set
    accepts (yes _) = ⊤
    accepts (no _) = ⊥
    proof : ∀ {P : Set₁} (d : Dec P) → accepts d → P
    proof (yes p) _ = p
    proof (no _) ()

  reordered : Order.SameType
  reordered = proof Order.same? tt
  distinct : ¬ U.Shape
  distinct h = snd h var tt
  fill : E.Ext U.Old.walls → E.Ext U.New.walls
  fill = U.adapt

  module Extra = Add.Candidate ⊤
  value = Extra.P.lam seven (Result.sound (more all empty) tt)
  stronger : Extra.Fits value
  stronger = proof (Extra.check value) tt
  unknown : ¬ Extra.Fits (Extra.P.variable₀ tt)
  unknown h = fst h var tt

  module Fields = Lose.Map unit? (λ _ → ℕ × Bool) (λ _ → ℕ) (λ _ → fst) (λ _ → 7 , true)
  module Get (p : E.Ext Fields.Old.walls) where
    open Fields.Apply (λ (_ : ⊤) → p)
    open Lose.Candidate ⊤ using (Fits; check; module P)
    input = P.eta (P.variable₀ tt)
    allowed : Fits input
    allowed = proof (check input) tt
    old : E.apply (adapt input allowed) (λ ()) (λ _ → end false) ≡ 7
    old = old-face input allowed (λ ()) _ (inl refl)
    free-field : E.apply (adapt input allowed) (λ ()) var ≡ fst (E.apply p (λ ()) var)
    free-field = refl

    module Change = Retype allowed using (module Left; module Right; module Q; module After)
    module Q = Change.Q using (variable₀; whnf)
    output = Q.variable₀ tt
    module Close = Change.After (λ ()) var (λ _ → end false) using (ρ′; σ′; sound-at)
    -- A comparison that ignores the view sees exactly the same
    -- neutral. At zero the two weak-head forms actually differ.
    now : P.whnf input (λ ()) var ≡ Q.whnf output (λ ()) var
    now = refl
    later : ¬ (P.whnf input Close.ρ′ Close.σ′ ≡ Q.whnf output Close.ρ′ Close.σ′)
    later ()
    field-at-zero : fst (Change.Left.reduce input Close.ρ′ Close.σ′) ≡
      Change.Right.reduce output Close.ρ′ Close.σ′
    field-at-zero = Close.sound-at input output now

-- The diagonal case of kan_fibres_follow_the_actual_coordinates_and_the_remaining_applications.
-- In this small family the two closed results are Int and Ref[Int].
-- A neutral q@y can still become Ref[Int] at y=1.
module Diagonal where
  open Source heads Bool ⊤
  open Terms heads using (Expr; equal; replace)
  a : TypeIndex
  a = atom false
  int : ∀ {V} → Expr V
  int = inr tt , atom false
  ref q-at-y : Term
  ref = inr tt , atom true
  q-at-y = inr tt , neutral false (bound true)
  shape = λ b → join (at false false) (meet (at false true) (at true b))
  rows : ∀ b → Rows (shape b)
  rows b = more (entry q-at-y) (entry ref)
  open AtType a using (Well; module Checker)
  open Checker (block bit unit?)
  ok : ∀ b → Well (rows b)
  ok false = Result.sound (rows false) tt
  ok true = Result.sound (rows true) tt

  -- One allowed closed carrier, tested after all the coordinates
  -- have been applied. The concrete test is stable by computation.
  IsInt : (w : World ⊤) → Expr (Names w) → Set
  IsInt _ t = t ≡ int
  stays : ∀ {w v} (f : w ⇒ v) t → IsInt w t → IsInt v (replace (ren f) t)
  stays f t e = cong (replace (ren f)) e

  module On (b : Bool) where
    module P = Projection.Over heads a (rows b) (ok b) ⊤ using (eta; alias; variable₀)
    p = P.eta (P.alias (P.variable₀ tt))
    open Reachable.Actual.Check.Inspect heads a (rows b) (ok b) p var (λ _ → var tt)
      IsInt stays unit? (λ _ t → equal unit? t int) public using (Valid; Failure; decide)
    Accepted : Valid ⊎ Failure → Set
    Accepted (inl _) = ⊤
    Accepted (inr _) = ⊥
    Bad : Valid ⊎ Failure → Set
    Bad (inl _) = ⊥
    Bad (inr (σ , _)) = σ tt ≡ end true

  -- x=1 & y=0 is not reachable, while x=1 & y=1 is reached at i=1.
  accepted : On.Accepted false (On.decide false)
  accepted = tt
  witness : On.Bad true (On.decide true)
  witness = refl
