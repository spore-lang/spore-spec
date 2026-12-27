{-# OPTIONS --safe --without-K #-}

-- Both input and result change in the active name. Restriction
-- adds arguments, identifies others, and the return at a new
-- argument still contains all small types.
module Cartesian.Changing where

open import Foundation
open import Cartesian.Uniform hiding (fixed; reindex)
open import Cartesian.Faces using (Dim; var; end; free; bound; _+ᵈ_; act-dim; _·_)
open import Cartesian.Container using (IsSet)
open import Cartesian.ProbeTypes using (Code; family; module Model)
open import Cartesian.ProbeTest using (module Test)
open import Cartesian.ProbeLines using (one)
open import Cartesian.ProbeArrow using (module Interpretation)
open import Cartesian.FibrantProbe using (module Theory)
open import Cartesian.Axis using (module Display)
open import Cartesian.BindAxis using (module Bind)
open import Cartesian.Dependent using (Fib)
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules; module Derived)

-- At the open name the extra value is a bit. It is erased at
-- either endpoint. The first bit remains observable everywhere.
Extra : Dim ⊤ → Set
Extra (var _) = Bool
Extra (end _) = ⊤
base-at : ∀ d → Extra d
base-at (var _) = false
base-at (end _) = tt

A : Code (⊤ → Dim ⊤) (lsuc lzero)
A = (Bool × Set) , λ α _ → Bool × Extra (α tt) × Set

Result : Bool → Set₁
Result true = Set
Result false = (T : Set) → T

Local : Bool → Set₁
Local true = Set
Local false = Bool → Set
start₀-at : ∀ b → Local b
start₀-at true = Bool
start₀-at false _ = ⊤

B : family A (lsuc lzero)
B = (Result ∘ fst) , λ α x y z → Local (fst y) × Extra (α tt) × (snd (snd y) → Set)

bind : ⊤ → Dim (⊤ +ᵈ ⊥)
bind _ = var (bound tt)

module Example (R : Rules) where
  open Theory R one using (eq; Admits; fixed; travel; reindex; module Over)
  open Model R eq using (Env; pointwise; Query)
  open Test R eq using (module Criterion)
  open Bind R eq using (module Along)
  open Display R eq using (object)
  open Derived R using (funext)

  argument : Admits A
  fixed argument = Criterion.Build.all A (pointwise A (λ α z u a b p → cong (λ q → snd (snd q)) p))
  travel argument l s t z h = fst h , base-at _ , snd (snd h)

  returns : Over.Displayed A B
  fixed (returns δ x g) =
    let D = Over.result A B (λ ρ → ρ · δ) x g
    in Criterion.Build.all D (pointwise D (λ α z u a b p → cong (λ q → snd (snd q)) p))
  travel (returns δ x g) l s t z h = start₀-at _ , base-at _ , λ _ → ⊤

  module Form = Over.Given A B argument returns using (pure; module Runtime)
  L = object (Along.line bind A)
  root : World ⊥
  root = generic
  next = fresh root
  axis : Coord next
  axis = var (bound tt)
  start₀ : Coord next
  start₀ = end false

  open? : Dim ⊤ → Bool
  open? (var _) = true
  open? (end _) = false

  new : El L next start₀
  new = (true , Bool) , λ ρ → open? (ρ (bound tt)) , tt , Bool
  flat : El L next start₀
  flat = (true , Bool) , λ ρ → false , tt , Bool

  restrict : root ⇒ next
  restrict = FreshName.weaken root

  opened closed : Query next
  opened _ = var tt
  closed _ = end false

  key : El L next start₀ → Query next → Bool
  key x ρ = fst (snd x ρ)

  private
    different : ¬ (true ≡ false)
    different ()

    read-key : ∀ {w v : World ⊥} (f : w ⇒ v) (x : El L w (end false)) (ρ : Query v) →
      fst (snd (res L f {end false} refl x) ρ) ≡ fst (snd x (ρ · ren f))
    read-key f (z , g) ρ = kept (Display.follow R eq f {end false} refl ρ) (g (ρ · ren f))
      where
        kept : ∀ {a b} (p : a ≡ b) u →
          fst (subst (λ γ → snd (Along.line bind A) γ z) p u) ≡ fst u
        kept refl u = refl

  no-origin : ∀ x → ¬ (res L restrict {end false} refl x ≡ new)
  no-origin x p = different (trans (sym (cong (λ h → key h opened) p))
    (trans (read-key restrict x opened)
      (trans (cong (λ ρ → fst (snd x ρ)) (funext λ ())) (trans
        (sym (read-key restrict x closed)) (cong (λ h → key h closed) p)))))

  distinct : ¬ (new ≡ flat)
  distinct p = different (cong (λ x → key x opened) p)

  merge : res L (use {w = root} (end false)) {start₀} refl new ≡
          res L (use {w = root} (end false)) {start₀} refl flat
  merge = refl

  module Runtime (S : Signature) (s : IsSet (Command S)) where
    module Run = Form.Runtime S s using (protected; module Active)
    module Active = Run.Active bind using (functions; whole; coe; natural-call; apply-fill; module Local;
                                          returns; module Change; module Reindex)
    higher : IsSet (Fib Active.returns next start₀ new) → IsSet Set
    higher h p q = trans (sym (compute p)) (trans (cong (cong fst)
       (h (cong pack p) (cong pack q))) (compute q))
      where
        pack : Set → Fib Active.returns next start₀ new
        pack T = T , λ ρ → start₀-at _ , tt , λ _ → ⊤
        compute : ∀ {X Y} (p : X ≡ Y) → cong fst (cong pack p) ≡ p
        compute refl = refl

    missing : El L next start₀
    missing = (false , Bool) , snd new
    no-force : ¬ (El Active.functions next start₀ → Fib Active.returns next start₀ missing)
    no-force = Active.Local.no-force next start₀ missing (λ a → fst a ⊥)

    -- No side condition on the result of this first formation
    -- before using it as the input of another runtime function.
    open Interpretation R S s using (arrow)
    F = arrow A B
    same-type : family F (lsuc lzero)
    same-type = (λ _ → fst F) , λ α _ _ → snd F α
    valid : Over.Displayed F same-type
    valid δ x u = reindex δ F Run.protected
    module Twice = Over.Given.Runtime F same-type Run.protected valid S s using (protected; module Active)
    nested : Kan (Twice.Active.functions bind)
    nested = Twice.Active.whole bind
