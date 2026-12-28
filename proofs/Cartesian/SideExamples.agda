{-# OPTIONS --safe --without-K #-}

module Cartesian.SideExamples where

open import Foundation
open import Cartesian.Faces using (Dim; end; var; bound; free; at; const; join; either; diagonal; surface; Cof; Active)
open import Cartesian.Decision using (Decide)
open import Cartesian.Uniform using (Side)
open import Cartesian.Kripke using (carry)
open import Cartesian.FaceCases using (module Names)
open import Cartesian.SideTerms using (Symbols; module Syntax)
open import Cartesian.CheckSystem using (Cover; one; union)
open import Cartesian.CheckSides using (module Checks)

bit : Decide Bool
bit false false = yes refl
bit false true = no λ ()
bit true false = no λ ()
bit true true = yes refl

-- Two independent paths with the same endpoints, and one binary
-- operation. Either path can be a nontrivial universe loop.
symbols : Symbols
Symbols.Sort symbols = ⊤
Symbols.Vertex symbols _ = Bool
Symbols.Edge symbols _ = Bool
Symbols.Op symbols _ = ⊤
Symbols.ends symbols _ b = b
Symbols.dom symbols _ = tt
Symbols.arg symbols _ = tt
Symbols.vertex? symbols = bit
Symbols.edge? symbols = bit
Symbols.op? symbols _ _ = yes refl

open Syntax symbols hiding (at)
open Checks symbols

i j : Dim Bool
i = var false
j = var true

same : Cof Bool
same = diagonal i j
bottom : Cof Bool
bottom = surface (at true false)

-- i = j does not entail (j = 0 | j = 1). The failing point has
-- two copies of a *variable*, even though both endpoint tests pass.
module Free where
  open import Cartesian.Decision using (module Test)
  ends-of-j : Cof Bool
  ends-of-j = surface (join (at true false) (at true true))
  module Find = Names.Under bit same (Side ends-of-j) (λ f → carry f ends-of-j)
  result = Find.verify (Test.active? bit ends-of-j)
  fails : Find.Valid ⊎ Find.Failure → Set
  fails (inl _) = ⊥
  fails (inr (α , _)) = (α false ≡ var true) × (α true ≡ var true)
  detected : fails result
  detected = refl , refl

p q : Line Bool tt
p = neutral false (bound tt)
q = neutral true (bound tt)

-- Source i is unconstrained. In the first clause only, the last
-- argument p@j reduces to its left endpoint. The two sides agree
-- precisely where both are required.
module Local where
  a : Normal Bool tt
  a = node tt (neutral false false) (atom false)
  l r : Line Bool tt
  l = node tt p (neutral false (free true))
  r = node tt p (atom false)
  walls : Cover Bool (Line Bool tt) (either bottom same)
  walls = union (one l) (one r)
  distinct : ¬ (l ≡ r)
  distinct ()
  open Box i a
  ok : Compatible walls
  ok = Outcome.accept walls (check bit walls) tt

  -- Forgetting the local guard makes the cap equation fail.
  global : Cover Bool (Line Bool tt) (surface (const true))
  global = one l
  rejected : Conflict global global
  rejected = Outcome.failure global (check bit global) (λ ())

  -- Identifying i with j makes the second side total.
  δ : Bool → Dim ⊤
  δ _ = var tt
  module New = Change.Recheck δ i a walls ok
  rechecked : Box.Compatible (var tt) (sub δ a) (shift δ walls)
  rechecked = New.compatible

-- Equal endpoints cannot certify agreement of the sides. Keeping
-- the filling variable fresh detects the conflict even when the
-- ambient equations force the source and target to endpoints.
module Interior where
  bad : Cover Bool (Line Bool tt) (either bottom bottom)
  bad = union (one p) (one q)
  open Box {X = Bool} {tt} (end false) (atom false)
  rejected : Conflict bad bad
  rejected = Outcome.failure bad (check bit bad) (λ ())
  cannot : ¬ Compatible bad
  cannot = reject bad rejected
