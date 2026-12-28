{-# OPTIONS --safe --without-K #-}

-- Closed traces, their structural maps and comparison with the
-- actual runtime semantics at any argument of a dependent family.
module Cartesian.Traces where

open import Foundation
open import Cartesian.Faces using (end)
open import Cartesian.Uniform using (generic; Line; El; res)
open import Cartesian.Dependent using (Family; Fib; push)
open import Cartesian.Container using (IsSet; SetAt; discrete; pair-at; module SetRules)
open import Cartesian.RuntimeArrow using (module Runtime; module TraceMap; module TraceLaws)
open import Cartesian.Guarded using (cut; module Model)
open import Cartesian.Higher using (Iso; iso)
open import PathRules using (Rules; module Derived)
open import Task.Tree using (Signature; Command)

-- Use actual observation types and truncations, also on the
-- individual cells. The dummy index has no transitions of its own.
private
  unit-line : Line ⊤ lzero
  El unit-line _ _ = ⊤
  res unit-line _ _ = id

  flat : ∀ {i} → Set i → Family unit-line i
  Fib (flat U) _ _ _ = U
  push (flat U) _ _ _ = id

module Trees (R : Rules) (S : Signature) (commands : IsSet (Command S)) where
  open Model R S commands
  open Derived R using (funext)
  module T {i} (U : Set i) = Runtime R S commands (flat U)
  module Map {i j} {U : Set i} {V : Set j} (f : U → V) =
    TraceMap R S commands (flat U) (flat V) {generic} {end false} {tt} {generic} {end false} {tt} f

  View : ∀ {i} → Set i → ℕ → Set i
  View U n = T.View U n generic (end false) tt

  Program : ∀ {i} → Set i → Set i
  Program U = T.Trace U generic (end false) tt

  private
    identity-step : ∀ {i} {U : Set i} n (v : View U n) → Map.go (id {A = U}) n v ≡ v
    identity-step zero cut = refl
    identity-step (suc n) (done , g) = refl
    identity-step (suc n) (delay , g) = cong (delay ,_) (funext λ h → identity-step n (g h))
    identity-step (suc n) (request c , g) = cong (request c ,_) (funext λ h → identity-step n (g h))

  map-unit : ∀ {i} {U : Set i} (z : Program U) → Map.lift id z ≡ z
  map-unit {U = U} z = T.Equality.ext U λ n → identity-step n (T.observe z n)

  map-compose : ∀ {i j k} {U : Set i} {V : Set j} {W : Set k}
                (f : U → V) (g : V → W) (z : Program U) →
                Map.lift g (Map.lift f z) ≡ Map.lift (g ∘ f) z
  map-compose {U = U} {W = W} f g z = T.Equality.ext W λ n → step n (T.observe z n)
    where
      step : ∀ n (v : View U n) → Map.go g n (Map.go f n v) ≡ Map.go (g ∘ f) n v
      step zero cut = refl
      step (suc n) (done , k) = refl
      step (suc n) (delay , k) = cong (delay ,_) (funext λ h → step n (k h))
      step (suc n) (request c , k) = cong (request c ,_) (funext λ h → step n (k h))

  -- No return at any finite observation. The result type may
  -- have higher cells. Only this particular point is discrete.
  module Silent {i} (U : Set i) where
    view : ∀ n → View U n
    view zero = cut
    view (suc n) = delay , λ _ → view n

    shorter : ∀ n → T.drop U n {generic} {end false} {tt} (view (suc n)) ≡ view n
    shorter zero = refl
    shorter (suc n) = cong (delay ,_) (funext λ _ → shorter n)

    z : Program U
    T.observe z = view
    T.truncate z = shorter

    point : SetAt z
    point = T.trace-at U generic (end false) tt z all
      where
        open SetRules R
        all : ∀ n → SetAt (view n)
        all zero = prop (λ _ _ → refl)
        all (suc n) = pair-at (discrete node) (pi-at λ _ → all n)

  silent-map : ∀ {i j} {U : Set i} {V : Set j} (f : U → V) →
               Map.lift f (Silent.z U) ≡ Silent.z V
  silent-map {U = U} {V = V} f = T.Equality.ext V proof
    where
      proof : ∀ n → Map.go f n (Silent.view U n) ≡ Silent.view V n
      proof zero = refl
      proof (suc n) = cong (delay ,_) (funext λ _ → proof n)

  module ActualAt {X i j} {A : Line X i} (B : Family A j) w t x where
    module Actual = Runtime R S commands B
    U = Fib B w t x
    module Read = TraceMap R S commands B (flat U) {w} {t} {x} {generic} {end false} {tt} id
    module Write = TraceMap R S commands (flat U) B {generic} {end false} {tt} {w} {t} {x} id
    representation : Iso (Actual.Trace w t x) (Program U)
    representation = iso Read.lift Write.lift
      (TraceLaws.Round.exact R S commands B (flat U) {w} {t} {x} {generic} {end false} {tt} id id (λ _ → refl))
      (TraceLaws.Round.exact R S commands (flat U) B {generic} {end false} {tt} {w} {t} {x} id id (λ _ → refl))

  -- Evaluate one projected trace before or after a Cartesian
  -- restriction. This compares actual traces, including requests.
  module Project {X i j l} {A : Line X i} (B : Family A j) {w v : Cartesian.Uniform.World X}
                 (f : Cartesian.Uniform._⇒_ w v) {t u}
                 (e : Cartesian.Faces.act-dim (Cartesian.Uniform.ren f) t ≡ u)
                 {x y} (p : res A f e x ≡ y) {Z : Set l} (g : Fib B v u y → Z) where
    module M = Runtime R S commands B
    module O = ActualAt B w t x
    module N = ActualAt B v u y
    module P = Map (g ∘ push B f e p)
    module Q = Map g

    exact : ∀ c → Q.lift (N.Read.lift (push M.computation f e p c)) ≡ P.lift (O.Read.lift c)
    exact c = T.Equality.ext Z λ n → lemma n (M.observe c n)
      where
        lemma : ∀ n (z : M.View n w t x) →
          Q.go n (N.Read.go n (push (M.stage n) f e p z)) ≡ P.go n (O.Read.go n z)
        lemma zero z = refl
        lemma (suc n) (done , k) = refl
        lemma (suc n) (delay , k) = cong (delay ,_) (funext λ r → lemma n (k r))
        lemma (suc n) (request q , k) = cong (request q ,_) (funext λ r → lemma n (k r))
