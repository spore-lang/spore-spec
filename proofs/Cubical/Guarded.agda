{-# OPTIONS --safe --cubical #-}

-- Regression for the ordinary Cartesian theorem. The payload is a
-- constant presheaf of small types with a nontrivial internal loop.
-- This is not a construction of the Cartesian universe of codes.
module Cubical.Guarded where

open import Foundation hiding (map)
open import Task.Tree using (∅; Command)
open import Cartesian.Faces using (end; var; bound)
open import Cartesian.Filling using (Box)
open import Cartesian.Uniform
open import Cartesian.Coherence using (Lifts)
open import Cartesian.Container using (IsSet)
open import Cartesian.Guarded using (module Model; cut)
open import Cartesian.GuardedLimit using (module Constant)
open import Cartesian.Dependent using (Section; val; moves; Family; Fib; push; along)
-- Keep the shared dependencies of the examples in scope before
-- loading the examples themselves in the interface-free proof pass.
import Cartesian.Argument
open import Cartesian.RuntimeArrow using (module Fixed; module Runtime)
open import Cartesian.Kripke using (module Maps; one; Product)
import Cartesian.Bits
import Cartesian.Context
import Cartesian.Branch
import Cartesian.Exponential
import Cartesian.Reversible
import Cartesian.Transition
import Cartesian.Square
import Cartesian.Collision as Collision
import Cartesian.Associativity as Assoc
import Cartesian.Higher
import Cartesian.Singular
import Cartesian.FamilySpace
import Cartesian.SingularArrow as ArrowProbes
import Cartesian.Descent
import Cartesian.Strings
import Cartesian.Generic as Generic
import Cartesian.FunctionExamples as Functions
import Cartesian.Components
import Cartesian.Profiles as Profiles
open import Cubical.Identity using (Path; constant; map; transport)
open import Cubical.Erasure using (Empty)
open import Cubical.Kernel using (model; module Bridge)
open import Cubical.Glue using (negation; to-path; distinct-loops; via-id; flip)
import Cubical.Presentation
import Cubical.Singular as Segments
open Box

private
  module Flat {i} (A : Set i) where
    line : Line ⊤ i
    El line _ _ = A
    res line _ _ a = a

    K : Kan line
    fill (K b) w _ = cap (box b w)
    same (K b) w = refl
    on-wall (K {r = r} {φ = φ} b) w t p =
      trans (sym (trans (side (start r w)) (attach (box b w) p))) (side t)
      where
        z = var (bound tt)
        side : ∀ s → wall (box b (fresh w)) z (extend φ w p) ≡ wall (box b w) s p
        side s = wall-res b (use s) {z} refl (extend φ w p) p
    natural (K b) f e = base-res b f

  codes = Flat.line Set
  K = Flat.K Set

  discrete : IsSet (Command ∅)
  discrete {()} p q

module P = Constant model ∅ discrete codes

stable : Preserves P.forget K K
stable m w refl = caps m w

module Total = P.Fill K stable

whole : Kan P.C.all
whole = Total.kan

open Model model ∅ discrete
open P.C.T.Cone

Result : Set₁
Result = El P.C.all generic (end false)

ret : Set → Result
observe (ret A) zero = cut
observe (ret A) (suc _) = done , λ _ → A
truncate (ret A) zero = refl
truncate (ret A) (suc _) = refl

first : Result → Set
first c with observe c 1
... | done , k = k tt
... | delay , _ = Bool
... | request () , _

-- Observing one step reflects the distinction between these two paths.
survives : Path (constant (ret Bool)) (map ret (to-path negation)) → Empty
survives h = distinct-loops (λ i j → first (h i j))

not-set : IsSet Result → Empty
not-set h = survives (Bridge.id-set→set h _ _)

-- Loop lifting is a genuine condition on time-dependent payloads.
private
  point : ⊤ → Set
  point _ = Bool

  trivial : ∀ {x y : ⊤} (q : x ≡ y) → cong point q ≡ refl
  trivial refl = refl

  reject : refl ≡ Bridge.path-to-id (to-path negation) → Empty
  reject h = distinct-loops (subst (λ p → Path (Bridge.id-to-path p) (to-path negation))
                                 (sym h) (Bridge.round-path (to-path negation)))

not-automatic : Lifts point → Empty
not-automatic lifts with lifts tt (Bridge.path-to-id (to-path negation))
... | q , e = reject (trans (sym (trivial q)) e)

-- X ranges over types, and the return value inhabits X. In particular
-- transporting a value over the negation loop cannot be erased.
module Decode where
  module Arrow = Fixed model ∅ discrete {A = Set} Flat.line

  stable-at : ∀ X → Preserves (Arrow.T.forget X) (Flat.K X) (Flat.K X)
  stable-at X m w refl = caps m w

  module F = Arrow.Build Flat.K stable-at
  whole-arrow : Kan Arrow.arrow
  whole-arrow = F.kan

  -- A raw list of pointwise witnesses is too weak for treating every
  -- section as coherent. Here the identity restriction flips a bit.
  decode : Family codes lzero
  Fib decode _ _ X = X
  push decode f e p = subst (λ X → X) p

  switch : Bool ≡ Bool
  switch = Bridge.path-to-id (to-path negation)

  bad : Section codes
  val bad w t = Bool
  moves bad f {end true} e = switch
  moves bad f {end false} e = refl
  moves bad f {var _} e = refl

  private
    transport-agrees : ∀ {X Y : Set} (p : X ≡ Y) x →
                       subst (λ Z → Z) p x ≡ transport (λ Z → Z) p x
    transport-agrees refl x = refl

    computes : ∀ b → subst (λ X → X) switch b ≡ flip b
    computes true = trans (transport-agrees switch true) (Bridge.path-to-id (via-id (to-path negation) true))
    computes false = trans (transport-agrees switch false) (Bridge.path-to-id (via-id (to-path negation) false))

    impossible : ∀ b → flip b ≡ b → ⊥
    impossible false ()
    impossible true ()

  no-unrestricted : ¬ Kan (along decode bad)
  no-unrestricted H = impossible b (trans (sym (computes b)) fixed-point)
    where
      module Op = Operations H
      input : Tube (along decode bad) (end false) Op.vacant
      input = Op.empty-tube (λ _ → true) (λ _ → refl)
      b = fill (H input) generic (end true)
      fixed-point = natural (H input) (keep generic) {end true} refl

-- A changing domain, with a dependent result that is not a set
-- even at a single cube. The reversible presentation needs no
-- uniqueness assumption on paths in the universe of small types.
module Moving where
  Value : Bool → Set₁
  Value false = (X : Set) → X
  Value true = Set

  module D = Functions.Switch model ∅ discrete {X = Bool} Value
  moving-arrow : Kan D.H.P.functions
  moving-arrow = D.whole

  multiple : IsSet (Fib D.T.B generic (end false) true) → Empty
  multiple h = distinct-loops (Bridge.id-set→set h _ _)

  module Identify = D.Reindex {⊤} (λ _ → var tt)
  open Identify public using (substitute)

-- A concrete obstruction to using the raw Σ of a function and its
-- naturality paths in a higher metatheory. The same function that
-- returns Bool admits two different proofs of naturality.
module Witnesses where
  unit-line : Line ⊤ lzero
  El unit-line _ _ = ⊤
  res unit-line _ _ _ = tt
  output : Family unit-line (lsuc lzero)
  Fib output _ _ _ = Set
  push output _ _ _ X = X

  module T = Runtime model ∅ discrete output
  module M = Maps model T.computation

  emit : ∀ w t → Set → T.Trace w t tt
  T.observe (emit w t X) zero = cut
  T.observe (emit w t X) (suc n) = done , λ _ → X
  T.truncate (emit w t X) zero = refl
  T.truncate (emit w t X) (suc n) = refl

  g : M.Raw generic (end false)
  g v u f x = emit v u Bool

  canonical : M.Natural g
  canonical v u f z l k x y e = T.Equality.ext λ where
    zero → refl
    (suc _) → refl

  witness : Bool ≡ Bool → M.Natural g
  witness p v u f z l k x y e = trans (canonical v u f z l k x y e) (cong (emit z l) p)

  private
    extract : T.Trace generic (end false) tt → Set
    extract z with T.observe z 1
    ... | done , f = f tt
    ... | delay , _ = Bool
    ... | request () , _

    cancel : ∀ {i} {A : Set i} {a b : A} (p : a ≡ b) (q : b ≡ b) →
             trans p refl ≡ trans p q → refl ≡ q
    cancel refl q e = e

    read : (p : Bool ≡ Bool) → cong extract (cong (emit generic (end false)) p) ≡ p
    read p = recover Bool p
      where
        recover : ∀ X (e : Bool ≡ X) → cong extract (cong (emit generic (end false)) e) ≡ e
        recover X refl = refl

  not-unique : M.Unique → Empty
  not-unique unique = reject different
    where
      p = Decode.switch
      at-id = one {w = generic {X = ⊤}} (end false)
      eq = cong (λ (h : M.Natural g) → h generic (end false) at-id generic (end false) at-id tt tt refl)
                (unique generic (end false) g (witness refl) (witness p))
      path = canonical generic (end false) at-id generic (end false) at-id tt tt refl
      different : refl ≡ p
      different = trans (cong (cong extract) (cancel path (cong (emit generic (end false)) p) eq)) (read p)

-- This rules out every uniform implementation of the old interface,
-- including implementations unrelated to the raw Σ presentation.
no-uniform-product : ∀ {k : Set → Level} →
  (∀ Y → Product (Collision.Test.T.computation model Y) (k Y)) → Empty
no-uniform-product products = reject (Collision.Obstruction.collapse model products Decode.switch)

-- Taking the whole space of maps out of any probe cube preserves
-- the computation type. It cannot repair separation by values.
module ProbedCollision (V : Set) where
  module Tested (Y : Set) = ArrowProbes.Probes model ∅ Collision.empty (Collision.Test.B model Y)
    Segments.Segment Segments.ends (λ x → Bridge.path-to-id (Segments.shrink x)) V

  impossible : ∀ {k : Set → Level} →
               (∀ Y → Product (Tested.T′.computation Y) (k Y)) → Empty
  impossible {k} p = no-uniform-product {k} λ Y → Tested.Reverse.product Y (p Y)

-- Even a pointwise split embedding of the original argument
-- diagram into a single internal family would undo this collision.
module NoEmbedding {i} (F : Segments.FamiliesAt.Context ⊤ → Set i) where
  module L = Segments.FamiliesAt.Family F
  open Cartesian.Higher using (decode) renaming (back to recover-value)

  impossible : (put : ∀ w → El Collision.A w (end false) → El L.line w (end false))
               (get : El L.line generic (end false) → Bool) →
               (∀ x → get (put generic x) ≡ x) →
               (∀ x → res L.line Collision.collision {end false} refl (put generic x) ≡
                      put Collision.merged tt) → ⊥
  impossible put get section moves-to = different (trans (sym (recover false)) (recover true))
    where
      d = L.restriction-iso Collision.collision {end false} refl
      recover : ∀ x → get (decode d (put Collision.merged tt)) ≡ x
      recover x = trans (cong get (trans (cong (decode d) (sym (moves-to x))) (recover-value d (put generic x))))
                        (section x)
      different : false ≡ true → ⊥
      different ()

module NonInvertible where
  module E = Collision.Test model Bool
  whole-arrow : Kan E.Whole.object
  whole-arrow = E.Whole.whole

  -- Equal answers before and after the collision, different functions.
  different : E.code refl ≡ E.code Decode.switch → Empty
  different h = reject (Collision.faithful model Bool refl Decode.switch h)

  distinct-fills : fill (E.Example.solution refl) generic (end true) ≡
                   fill (E.Example.solution Decode.switch) generic (end true) → Empty
  distinct-fills h = different
    (trans (sym (E.Example.retained refl)) (trans h (E.Example.retained Decode.switch)))

-- A different non-invertible domain: the profile loop has no
-- preimage, and its own return fibre is the universe of small types.
module NewInput where
  Value : Bool → Set₁
  Value false = Set
  Value true = (X : Set) → X

  module L = Profiles.Higher model ∅ discrete Value
  module D = L.Instance Bool
  whole-arrow : Kan (L.H.functions {Bool})
  whole-arrow = D.whole

  higher : IsSet (Fib D.B.B Profiles.wide (end false) Profiles.loop) → Empty
  higher h = distinct-loops (Bridge.id-set→set h _ _)

  module Merge = L.Reindex {Bool} {⊤} (λ _ → var tt)
  open Merge public using (substitute)

-- The actual pure family admits coherent choices. There is no
-- operation preserving EVERY specified binary comparison.
module ThreeSteps where
  open Assoc.Twist Decode.switch
  incompatible : left chosen ≡ right chosen → Empty
  incompatible eq = reject (obstruction eq)

-- This domain does not admit the sufficient input factorization,
-- at any choice of representation level. Its path-carrying product
-- above still exists.
no-generators : ∀ {k} → Generic.Generators Collision.A k → Empty
no-generators {k} G = no-uniform-product {k = λ _ → k ⊔ lsuc lzero} products
  where
    open Cartesian.Transition using (laws; at-zero; displayed)
    module O = Cartesian.Reversible.LawsOver (laws Collision.domain at-zero)
    module F (Y : Set) = O.Guarded model ∅ Collision.empty (displayed (Collision.values Y) at-zero)
    products = λ Y → Generic.Represent.represent model (laws Collision.domain at-zero) G (F.full Y)

-- Descent codes at any ONE external test cube are sets. Even a
-- retraction through such a set cannot recover the old universe
-- fibre. Comparison must involve the whole cubical space.
no-single-cell : ∀ {i} {V : Set i} → IsSet V → (write : Set → V) → (read : V → Set) →
                 (∀ X → read (write X) ≡ X) → Empty
no-single-cell small write read section = reject
  (trans (sym (recover refl))
    (trans (cong (lift {Bool}) (small refl (cong write Decode.switch))) (recover Decode.switch)))
  where
    lift : ∀ {Y} → write Bool ≡ write Y → Bool ≡ Y
    lift {Y} p = trans (sym (section Bool)) (trans (cong read p) (section Y))

    cancel : ∀ {X Y : Set} (p : X ≡ Y) → trans (sym p) p ≡ refl
    cancel refl = refl

    recover : ∀ {Y} (p : Bool ≡ Y) → lift {Y} (cong write p) ≡ p
    recover refl = cancel (section Bool)
