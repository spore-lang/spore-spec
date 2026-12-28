{-# OPTIONS --safe --without-K --two-level #-}

-- A universe path variable used twice, once through a transparent
-- definition, ordinary beta and dimension beta. The two presentations
-- must still yield the original transport on a newly active diagonal.
module Cartesian.SourceLoop where

open import Foundation hiding (cast)
import Foundation as F
open import Task.Tree using (Signature; Command)
open import Purity.Lattice using (pure)
open import Cartesian.Faces using (Dim; var; end; bound; either; _+ᵈ_)
open import Cartesian.Decision using (Decide)
open import Cartesian.SideTerms using (Symbols)
open import Cartesian.SideSyntax using (module Source)
open import Cartesian.SideExamples using (bit; symbols; same; bottom)
open import Cartesian.ObserverSyntax using (module Language; line)
open import Cartesian.SideFill using (module Interpret)
import Cartesian.PathSystem as Paths
import Cartesian.SideInterpretation as I
import Cartesian.ObserverModel as Sem
open import Cartesian.Paired using (left)
import Cartesian.Pointed as P
open import Cartesian.PointedGlue using (Univalence)
open import Cartesian.Container using (IsSet)
open import PathRules using (Rules)

letters : Symbols
letters = record symbols { Op = λ _ → ⊥ ; dom = λ () ; arg = λ () ; op? = λ () }

module Example (S : Signature) where
  open Language S hiding (same; B; p)
  open Source S letters (λ _ → lsuc lzero)
  B : Tm ε pure (U lzero)
  B = code (atom Bool)
  Loop = Eq line B B
  Γ₀ = ε ▻ Loop
  D : Scope Γ₀
  Scope.type D _ = U lzero
  Scope.value D _ = code (atom Bool [ drop ])
  Scope.path D _ = cast (codes-sub drop) top
  Scope.op D ()
  open In D
  p = path false
  alias : ∀ {A : Ty Γ₀ i} → Tm Γ₀ pure A → Tm Γ₀ pure A
  alias a = defined (cast (cancel a) (app (lam top) a))
  reduces : ∀ {A : Ty Γ₀ i} (a : Tm Γ₀ pure A) → alias a ≃ a
  reduces a = chain (unfold _) (chain (as-type (cancel a) (β-app top a)) (β-var a))

  cap : Expr Bool tt
  cap = leaf false (let-in (value false) top) (chain (β-let _ top) (β-var _))
  direct copied : Expr (⊤ +ᵈ Bool) tt
  direct = at-path false p identical (var (bound tt))
  copied = beta (at-path false (alias p) (reduces p) (var tt)) (λ _ → var (bound tt))
  sides : Sides Bool tt (either same bottom)
  sides = append (on direct) (on copied)
  module CheckAll = Check (end false) cap sides
  ok : CheckAll.Valid
  ok = CheckAll.accept (CheckAll.decide bit) tt

  module Given (M : Rules) (s : IsSet (Command S)) {V} (dv : Decide V) (u : ∀ {i} → Univalence i)
      (q : Bool ≡ Bool) where
    J = ⊤ → Dim V
    open Sem.For M S s J V u using (Env)
    γ : P.El (left (Env Γ₀))
    γ = (tt , q) , λ _ → tt , (λ _ _ → P.reset ⊤ tt)
    module C = I.For.Coefficients M S s J V u D γ using (model; module Fill; module Restricted; eval; TmType)
    σ : J → Bool → Dim V
    σ α _ = α tt
    module Filled = C.Fill dv σ (end false) cap sides ok using (initial; compatible; applied; module F)
    module Diagonal = C.Restricted dv id (λ _ → var tt) (end false) cap sides ok (inl refl)
    whole : Filled.F.value (end true) ≡ C.eval (value true)
    whole = trans (Diagonal.whole (end true)) (Paths.Edge.target M V (C.TmType (type tt))
      (C.eval (value false)) (C.eval (value true)) (C.eval p))

    module R = Interpret.Recover M letters dv C.model {A = tt} σ false (compile sides) ok
      using (module Full)
    open R.Full (λ _ → inl refl , refl) public using (recovered; classified)
    read = F.cast (fst recovered) true
    computes : read ≡ F.cast q true
    computes = cong (λ e → F.cast (fst e) true) classified
