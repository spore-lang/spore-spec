{-# OPTIONS --safe --cubical #-}

-- Internal univalence. The equivalence being classified is the
-- path-contractible-fibre predicate on the actual function type.
-- This is different from equality of pointed structures.
module Cubical.InternalUnivalence where

open import Foundation
open import Cartesian.Pointed using (Type; El; reset)
open import Cartesian.PointedEquality using (module Lines)
open import Cartesian.PointedTransport using (module Run)
import Cartesian.GluePath as GluePath
import Cartesian.Isolation as Protected
import Cartesian.Paired as Paired
import Cartesian.PairedPath as Related
import Cartesian.CoeEquiv as CoeEquiv
open import Task.Tree using (Signature; Command)
open import Cartesian.Container using (IsSet)
import Cartesian.UniverseComposition as UniverseComposition
open import Cartesian.Faces using (Dim; end)
open import Cartesian.Decision using (Decide)
open import Cartesian.PointedEquiv
open import Cartesian.Higher using (Iso; iso; encode; module Identity)
open import Cubical.Kernel using (model; module Bridge)
open import Cubical.Identity using (Path)
open import Cubical.Glue using (single; Target; flip; negation)
open import Agda.Builtin.Cubical.Glue using (_≃_; equiv-proof)
open Bridge using (funext; id-to-path; path-to-id; round-id; round-path)

private
  variable
    i : Level

  -- Convert contractions, including the path inside each fibre.
  module Convert {i} {X Y : Set i} (f : X → Y) (y : Y) where
    P = Σ X λ x → Path (f x) y
    out : Fib f y → P
    out (x , p) = x , id-to-path p
    into : P → Fib f y
    into (x , p) = x , path-to-id p
    right : ∀ a → out (into a) ≡ a
    right (x , p) = cong (x ,_) (path-to-id (round-path p))
    left : ∀ a → into (out a) ≡ a
    left (x , p) = cong (x ,_) (path-to-id (round-id p))

    send : Contr (Fib f y) → Σ P (λ a → ∀ b → Path a b)
    send (a , h) = out a , λ b → id-to-path (trans (cong out (h (into b))) (right b))
    take : Σ P (λ a → ∀ b → Path a b) → Contr (Fib f y)
    take (a , h) = into a , λ b → trans (cong into (path-to-id (h (out b)))) (left b)

  send : {X Y : Set i} → Equiv X Y → X ≃ Y
  fst (send e) = fst e
  equiv-proof (snd (send e)) y = Convert.send (fst e) y (snd e y)
  take : {X Y : Set i} → X ≃ Y → Equiv X Y
  take (f , p) = f , λ y → Convert.take f y (equiv-proof p y)

  witness : (X : Set i) (z : Σ (Set i) (Equiv X)) → (X , identity X) ≡ z
  witness X (Y , e) = trans (cong (X ,_) (cong (id ,_) (Props.proof model id _ _)))
    (trans (cong convert (single X (Y , send e)))
      (cong (Y ,_) (cong (fst e ,_) (Props.proof model (fst e) _ _))))
    where
      convert : Target X → Σ _ (Equiv X)
      convert (Z , d) = Z , take d

  classify : (X Y : Set i) → Iso (X ≡ Y) (Equiv X Y)
  classify X = Identity.code X (Equiv X) (identity X) (witness X)

  acts : {X Y : Set i} (p : X ≡ Y) → encode (classify X Y) p ≡ path-to-equiv p
  acts refl = refl

-- Users of the theorem need its laws, not normalization of Glue.
opaque
  external : (X Y : Set i) → IsEquiv (path-to-equiv {X = X} {Y})
  external X Y = subst IsEquiv (funext acts) (snd (equiv (classify X Y)))

module For (V : Set) {J i} (A B : Type J i) where
  open Internal.Types V A B public using (P; to-equiv; forward; transport; module Codes)
  open Internal.Types.Given V A B (external (fst A) (fst B)) public
    using (univalent; to-path; ua; compute; round-equiv; round-path)

module Coercion {V} (eq : Decide V) {X i} (A B : Type (X → Dim V) i) where
  open Run.Along.Given model eq A B (external (fst A) (fst B)) public using (actual; converted)

module Both {V} (eq : Decide V) {J i} (A B : Paired.Pair J i) where
  module U = Related.For model V external A B using (module AtEquiv; module Coercion)
  module Path = U.AtEquiv
  open U.Coercion eq public using (actual; computes)

module Glue {V} (eq : Decide V) {X i} (A B : Type (X → Dim V) i) where
  module Line = GluePath.For model V external A B using (module AtEquiv)
  open GluePath.RunGlue model eq external A B public using (reconstruct; run; computes; converted)
  module Composition = UniverseComposition.For model eq {i} using (module Source)
  module Equivalence = CoeEquiv.AtContext model eq {X} {i} using (acts; coe)

-- Flip the shared bit. Send *both* local bits to true. This map
-- is a path equivalence internally, despite failing to preserve
-- the default false and even failing local injectivity.
module Flip where
  eq : Decide ⊤
  eq _ _ = yes refl
  J = ⊥ → Dim ⊤
  A : Type J lzero
  A = Bool , λ α b → reset Bool false

  module M = Internal.Pair ⊤ A A using (E; project; qualify; F)
  module C = Run model eq {⊥} {lzero} using (coe; agrees; module Along)
  module T = Coercion eq A A using (actual; converted)
  module U = For ⊤ A A using (ua; forward; round-equiv; round-path; transport; univalent)

  f : El M.F
  f = flip , λ _ _ _ → true
  e : El M.E
  e = M.qualify f (snd (take negation))
  input : El A
  input = true , λ _ → false
  output = apply A A (M.project e) input
  result = C.coe A A (U.ua e) input
  via-id = C.Along.via-id A A (U.ua e) input

  module Glued = Glue eq A A using (run; computes)
  by-glue : fst (Glued.run e input) ≡ false
  by-glue = fst (Glued.computes e input)

  path : El (Lines.Path ⊤ A result output)
  path = T.actual e input
  flipped : fst result ≡ false
  flipped = fst path
  converted : fst via-id ≡ false
  converted = fst (T.converted e input)

  -- The path computation cannot be promoted to equality of all
  -- the underlying data, let alone to a source reduction rule.
  different : ¬ (result ≡ output)
  different p = false≠true (cong (λ y → snd y (λ ())) (trans (sym (C.agrees A A (U.ua e) input)) p))
    where
      false≠true : ¬ (false ≡ true)
      false≠true ()

-- Witness the isolation results with exactly the same metatheory
-- as the positive universe and its nontrivial Boolean loop.
module Isolation (S : Signature) (s : IsSet (Command S)) where
  module I = Protected.For model S s using (module Boolean; module After)
  module Bits = I.Boolean Flip.J using (returns; no-force; no-demote; no-equivalence; module NoCast)
  open Bits.NoCast ⊤ external public using (no-path; no-id)
