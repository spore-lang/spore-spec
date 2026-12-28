{-# OPTIONS --safe --without-K --two-level #-}

-- boundary-implicit-result.sp. Each use below starts with one
-- occurrence of empty(), before elaboration of either endpoint.
module Cartesian.ListExamples where

open import Foundation hiding (cast)
open import Agda.Primitive using (SSet)
open import Agda.Builtin.String using (String; primStringEquality)
open import Arithmetic.Integer using (ℤ)
open import Cartesian.Faces using (Dim; Holds; var; end; bound; _+ᵈ_; const; at; join; meet; merge)
open import Cartesian.Decision using (Decide; bool?)
open import Cartesian.ImplicitLists
open import Cartesian.ObserverSyntax using (line; module Language)
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules)
open import Cartesian.Container using (IsSet)
open import Cartesian.PointedGlue using (Univalence)
open import Cartesian.Paired using () renaming (left to shared)
import Cartesian.ObserverModel as Sem
import Cartesian.Pointed as Points
import Cartesian.Extension as Ext
open import Purity.Lattice using (pure)
import Cartesian.ListBoundary as Boundary
import Cartesian.ListCall as Call
import Syntax as K
import Model as Core

resolve : String → Binding
resolve f with primStringEquality f "empty" | primStringEquality f "read"
... | true | _ = empty-list
... | false | true = effectful
... | false | false = missing

single : Decide ⊤
single _ _ = yes refl

-- false and true name the two element types Int and Bool.
carrier : Bool → Set
carrier false = ℤ
carrier true = Bool

ends : ⊤ → Bool → Bool ⊎ Bool
ends _ b = list b
open For resolve bool? single ends using (Expected; project)
open Boundary resolve bool? single ends using (module Block; module Lists; module Observer)

axis : Expected (⊤ +ᵈ ⊥)
axis = project tt (var (bound tt))
both = join (at tt false) (at tt true)
rhs : Rhs String Bool
rhs = omitted "empty"

module Line = Block single axis rhs both using (cs; module Success)
module Good = Line.Success tt using (checked; ds; derive)

start : fst (fst Good.ds) ≡ false
start = refl
finish : fst (fst (snd Good.ds)) ≡ true
finish = refl

-- Resolve a computed label to built-in syntax. The declarations
-- belong to the signature and do not refer to a side or a guard.
data Builtin : Bool → SSet where
  instance
    int : Builtin false
    bit : Builtin true
type : ∀ {b} → Builtin b → K.Ty K.ε lzero
type int = K.Int
type bit = K.Bool
meaning : ∀ {b} (t : Builtin b) → Core.interpret (type t) tt ≡ carrier b
meaning int = refl
meaning bit = refl

typed : ∀ {V} (σ : ⊤ +ᵈ ⊥ → Dim V) (h : Holds both (σ ∘ bound)) →
  ⦃ t : Builtin (fst (Good.derive σ h)) ⦄ → K.Tm K.ε (K.List (type t))
typed σ h ⦃ t ⦄ = Call.term rhs (type t)

point : Bool → ⊤ +ᵈ ⊥ → Dim ⊥
point b = merge (λ _ → end b) (λ ())
left : K.Tm K.ε (K.List K.Int)
left = typed (point false) (inl refl)
right : K.Tm K.ε (K.List K.Bool)
right = typed (point true) (inr refl)

-- An explicit Int does not work at the second endpoint. The
-- diagnostic names the offending clause, not just the whole cover.
module Fixed = Block single axis (explicit "empty" false) both using (result; failure; cs; module Check)
problem = Fixed.failure Fixed.result (λ ())
failing : Fixed.Check.Failure Fixed.cs → List (⊤ × Bool)
failing (inl (c , _)) = c
failing (inr _) = []
wrong-end : failing problem ≡ (tt , true) ∷ []
wrong-end = refl

-- Leaving i free on even one generic point matters.
square : Expected (Bool +ᵈ ⊥)
square = project tt (var (bound false))
module Free = Block bool? square rhs (join (at false false) (at true true)) using (result; rejects)
neutral = Free.rejects Free.result (λ ())

-- The three separately checked RHSs of overlap agree everywhere
-- they meet, even though they use three different surface forms.
module Overlap where
  module X = Block.Success bool? square rhs (join (at false false) (at false true)) tt
    using (rows; canonical)
  module Y = Block.Success bool? square brackets (meet (at false false) (at true false)) tt
    using (rows; canonical)
  module Z = Block.Success bool? square (explicit "empty" true) (meet (at false true) (at true true)) tt
    using (rows; canonical)
  open Lists.Output square using (module R; combine; well)
  walls = R.more X.rows (R.more Y.rows Z.rows)
  compatible : R.AtType.Well square walls
  compatible = well (combine X.canonical (combine Y.canonical Z.canonical))

-- After j := 1 there is no clause left. The checked rows restrict
-- to the empty system. Checking the raw call again would need an
-- argument at a neutral type, outside the vanished face.
corner = meet (at false false) (at true false)
drop-j : Bool → Dim ⊤
drop-j false = var tt
drop-j true = end true
module Old = Block bool? square rhs corner using (module Success)
module Cut = Lists.Change {Γ = ⊥} bool? single square rhs corner drop-j (λ ()) using (ψ; module New; module From)
module New = Cut.From (Old.Success.ds tt) using (Rest; module Fresh; necessary)
vanished : Cut.New.clauses Cut.ψ ≡ []
vanished = refl
no-hint : ¬ New.Rest
no-hint dead with dead vanished
... | _ , _ , ()
no-rerun : ¬ New.Fresh.Pass New.Fresh.result
no-rerun ok = no-hint (New.necessary ok)

-- On the diagonal the first clause disappears, and the second
-- becomes the new first clause. Re-run the checker independently.
module Diagonal where
  guard = join (meet (at false true) (at true false)) corner
  open Lists.Change.From {Γ = ⊥} bool? single square rhs guard (λ _ → var tt) (λ ())
    (Block.Success.ds bool? square rhs guard tt) using (sufficient; agrees; module Fresh)
  fresh = Fresh.accept Fresh.result (sufficient (λ ()))
  survivor : fst (fst (fst fresh)) ≡ false
  survivor = refl
  same-derivation = agrees (fst fresh) (point false) (inr (refl , refl)) (inr (refl , refl))

module Scoped (e : Rhs String Bool) = Block single axis e (const false) using (accept; result; rejects)
module Known = Scoped (explicit "empty" false)
module Unknown = Scoped (explicit "unknown" false)
module Effect = Scoped (explicit "read" false)
kept = Known.accept Known.result tt
unbound = Unknown.rejects Unknown.result (λ ())
impure = Effect.rejects Effect.result (λ ())

-- Use the actual bound path variable. No path between list types
-- is supplied as an axiom or constructed from its endpoints.
module Context (S : Signature) where
  open Language S hiding (Γ; single; p)
  open Observer S carrier using (label)
  family : ∀ {g} {Γ : Ctx g} → Ty Γ (lsuc lzero)
  family = Eq line (label (list false)) (label (list true))
  Γ = ε ▻ family
  p : Tm Γ pure family
  p = cast (then (codes-sub drop) (eq-cong (code-cong atom-sub) (code-cong atom-sub))) top
  open Observer.Context S carrier {Γ = Γ} (λ _ → p) using (normal; at-index; module Build; module Run)
  expected : Expected (⊤ +ᵈ ⊥)
  expected = normal (at-index tt (var (bound tt)))
  open Build single expected rhs using (generate; exact)
  generated = generate {cs = Line.cs} Good.checked
  same-rows = exact {cs = Line.cs} Good.checked

  -- As in left and right in the fixture, f is an input. The
  -- formation of its type does not assert that a section exists.
  module Project (M : Rules) (s : IsSet (Command S)) (J : Set) {V} (dv : Decide V)
      (u : ∀ {k} → Univalence k) (γ : Points.El (shared (Sem.For.Env M S s J V u Γ))) (α : J) where
    module E = Run single expected rhs both tt M s J dv u γ α using (module Apply; module At; module Walls)
    ρ : ⊥ → Dim V
    ρ ()
    module Given (f : Ext.Ext E.Walls.walls) where
      open E.Apply {⊤} (λ _ → f) using (whnf; variable₀; kernel)
      value = λ b → whnf (variable₀ tt) ρ (λ _ → end b)
      start-value : E.At.observe (merge (λ _ → end false) ρ) (inl refl) (value false) ≡ Core.sound left tt
      start-value = kernel (variable₀ tt) ρ _ (inl refl)
      finish-value : E.At.observe (merge (λ _ → end true) ρ) (inr refl) (value true) ≡ Core.sound right tt
      finish-value = kernel (variable₀ tt) ρ _ (inr refl)
