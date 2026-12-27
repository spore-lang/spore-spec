{-# OPTIONS --safe --without-K --two-level #-}

-- A syntactic observer of an arbitrary runtime arrow does not
-- need any hypothesis of relationality. The two implementations
-- being observed need not themselves be definable in the syntax.
module Cartesian.Observers where

open import Foundation hiding (cast)
open import Purity.Lattice using (pure; runtime)
open import Cartesian.ObserverSyntax using (module Language; strict; line)
import Cartesian.ObserverModel as Denote
open import Cartesian.Paired using (Value; together; fibre; at; l; left; module Products; module Effect)
  renaming (first to lhs)
open import Cartesian.PairedUnivalence using () renaming (maps to functions)
open import Cartesian.Isolation using (discrete)
import Cartesian.Isolation as Isolation
import Cartesian.Pointed as P
open import Cartesian.Container using (IsSet)
open import Task.Tree using (Signature; Command)
open import Cartesian.PointedGlue using (Univalence)
open import PathRules using (Rules)

module For (M : Rules) (S : Signature) (s : IsSet (Command S)) (J V : Set) (univ : ∀ {i} → Univalence i) where
  open Language S hiding (fibre)
  open Denote.For M S s J V univ using (Env; ty; term)
  open Effect M S s using (arrow)

  empty : Value (Env ε)
  empty = together (tt , λ _ → tt) (tt , λ _ → tt) refl

  module AtInput {g i j} {Γ : Ctx g} (A : Ty Γ i) (B : Ty (Γ ▻ A) j)
                 (γ : Value (Env Γ)) where
    open Products.AtValue (Env Γ) (ty A) (ty B) γ public using (Input; Output)
    C = arrow Input Output
    agrees : fibre (Env Γ) (ty (Arr runtime A B)) γ ≡ C
    agrees = refl
    module Use = Isolation.For.Observe M S s Input Output using (blind)

    module Observation (X : Set) where
      Function = Arr pure (Arr runtime A B) (atom X)
      -- A source term produces both interpretations and a proof
      -- comparing them, without requiring a separate certificate.
      interpret : Tm Γ pure Function → Value (functions C (discrete X J))
      interpret k = at (Env Γ) (ty Function) (term k) γ
      run : Tm Γ pure Function → P.El (left C) → X
      run k a = fst (l (term k)) (fst (lhs γ)) (fst a)
      independent : ∀ k a b → run k a ≡ run k b
      independent k = Use.blind X (interpret k)

      Context = Γ ▻ Arr runtime A B
      answer : Tm Context pure (atom X) → P.El (left C) → X
      answer k a = fst (l (term k)) (fst (lhs γ) , fst a)
      in-context : ∀ k a b → answer k a ≡ answer k b
      in-context k = independent (lam k)

  module Boolean where
    module Example = Isolation.For.Boolean M S s J using (now; unit; returns)
    module Probe = AtInput {Γ = ε} (atom ⊤) (atom Bool) empty
    open Probe.Observation Bool public using (Function; run; independent)
    open Example public
    no-force : (k : Tm ε pure Function) → (∀ b → run k (now b) ≡ b) → ⊥
    no-force k ok = different (trans (sym (ok false))
      (trans (independent k (now false) (now true)) (ok true)))
      where
        different : false ≡ true → ⊥
        different ()

    private
      Impl Logic : Ty ε lzero
      Impl = Arr runtime (atom ⊤) (atom Bool)
      Logic = Arr pure (atom ⊤) (atom Bool)

    -- A left inverse even just on the two promoted Boolean
    -- constants would yield a pure force operation.
    read-back : Tm ε pure (maps Impl Logic) → Tm ε pure Function
    read-back d = lam (cast (then (sub-cong atom-sub (single arg)) atom-sub)
      (app (cast (arr-sub drop) (apply-map (change-map d drop) top)) arg))
      where
        arg : Tm (ε ▻ Impl) pure (atom ⊤ [ drop ])
        arg = cast (inverse atom-sub) (literal tt)

    no-demote : (d : Tm ε pure (maps Impl Logic)) →
      (∀ b → fst (l (term d)) tt (fst (now b)) tt ≡ b) → ⊥
    no-demote d = no-force (read-back d)

    -- Exclude any candidate equivalence, including one constructed
    -- by higher-order code using the universe or path transport.
    no-equivalence : Tm ε pure (Equiv Impl Logic) → ⊥
    no-equivalence e = Isolation.For.Boolean.no-equivalence M S s J V
      (at (Env ε) (ty (Equiv Impl Logic)) (term e) empty)
    no-path : Tm ε pure (Eq line (code Impl) (code Logic)) → ⊥
    no-path p = no-equivalence (to-equiv p)
    no-id : Tm ε pure (Eq strict (code Impl) (code Logic)) → ⊥
    no-id p = no-path (convert p line)
