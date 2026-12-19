{-# OPTIONS --safe --without-K #-}

module Erasure.Cleanup where

open import Foundation
open import Task.Tree using (Signature; Command; Reply; Tree; done; ask; Rel; result; step; _≈_)
open import Task.Structured using (Cleanup; _≈ᶜ_; run-cleanup; Task; bracket; with-resource)
open import Erasure.Layout using
  (Layout; Full; Kept; compact; Expr; meaning; compile; simulate; Result; ok; invalid; Valid)

private
  variable
    i j : Level
    S : Signature

-- Convert a compacted `Tree S (Result ⊤)` cleanup computation back to
-- an uninterruptible `Cleanup S`, discarding the unit payload only after
-- issuing every request in order.
to-cleanup : Tree S ⊤ → Cleanup S
to-cleanup (done _) = Cleanup.done
to-cleanup (ask q k) = Cleanup.step q (λ r → to-cleanup (k r))

compile-cleanup : Tree S (Result ⊤) → Cleanup S
compile-cleanup (done _) = Cleanup.done
compile-cleanup (ask q k) = Cleanup.step q (λ r → compile-cleanup (k r))

cleanup-agrees : {t : Tree S ⊤} {u : Tree S (Result ⊤)} →
                 Rel Valid t u → to-cleanup t ≈ᶜ compile-cleanup u
cleanup-agrees (result refl) = _≈ᶜ_.done
cleanup-agrees (step q h) = _≈ᶜ_.step q (λ r → cleanup-agrees (h r))

-- Erasure of a cleanup expression over a layout `Γ` preserves the exact
-- uninterruptible `Cleanup S` request tree and never produces `invalid`.
record CompiledCleanup {i j} (Γ : Layout i j) (S : Signature) : Setω where
  constructor compiled-cleanup
  field
    source-expr : Expr Γ S ⊤

  full-cleanup : Full Γ → Cleanup S
  full-cleanup ρ = to-cleanup (meaning source-expr ρ)

  erased-cleanup : Kept Γ → Cleanup S
  erased-cleanup σ = compile-cleanup (compile source-expr σ)

  preserves : (ρ : Full Γ) → full-cleanup ρ ≈ᶜ erased-cleanup (compact Γ ρ)
  preserves ρ = cleanup-agrees (simulate source-expr ρ)

  no-invalid : (ρ : Full Γ) → ¬ (compile source-expr (compact Γ ρ) ≡ done invalid)
  no-invalid ρ eq = absurd-invalid (subst (Rel Valid (meaning source-expr ρ)) eq (simulate source-expr ρ))
    where
      absurd-invalid : {t : Tree S ⊤} → ¬ Rel Valid t (done invalid)
      absurd-invalid (result ())

-- Lifting a compacted cleanup into a `Task.Bracket`: the runtime release
-- closure captures only `Kept Γ` (never erased witnesses) and produces
-- the exact same cleanup command sequence under any total `Host S`.
run-cleanup-agrees : (h : Task.Tree.Host S) {c₁ c₂ : Cleanup S} →
                     c₁ ≈ᶜ c₂ → run-cleanup h c₁ ≡ run-cleanup h c₂
run-cleanup-agrees h _≈ᶜ_.done = refl
run-cleanup-agrees h (_≈ᶜ_.step q eq) = cong (q ∷_) (run-cleanup-agrees h (eq (h q)))

bracket-cleanup-erased : {Γ : Layout i j} {S : Signature} {q : Command S}
                         (h : Task.Tree.Host S)
                         (rel : Reply S q → CompiledCleanup Γ S)
                         (ρ : Full Γ) (r : Reply S q) →
                         run-cleanup h (CompiledCleanup.full-cleanup (rel r) ρ) ≡
                         run-cleanup h (CompiledCleanup.erased-cleanup (rel r) (compact Γ ρ))
bracket-cleanup-erased h rel ρ r =
  run-cleanup-agrees h (CompiledCleanup.preserves (rel r) ρ)

-- Compacted `with_resource` constructor where the release closure sees
-- only the retained layout `Kept Γ`, matching independent compilation.
erased-bracket : {Γ : Layout i j} {S : Signature} {A : Set}
                 (acq : Command S)
                 (use : Reply S acq → Task S A)
                 (rel : Reply S acq → CompiledCleanup Γ S)
                 (σ : Kept Γ) → Task S A
erased-bracket acq use rel σ =
  with-resource acq use (λ r → CompiledCleanup.erased-cleanup (rel r) σ)
