{-# OPTIONS --safe --without-K #-}

-- Runtime bodies and their sequential composition in an arbitrary
-- dependent environment. The result of the first computation
-- indexes the second one. It is only available under protection.
module Cartesian.ProtectedTerms where

open import Foundation
open import Cartesian.Pointed using (Type; El; paired; Family; sum; specialize; product; forget; pull; module Runtime)
open import Cartesian.OpenProducts using (Term; evaluate; module Scope; module Reindex)
open import Cartesian.ProbeTypes using (Hom)
open import Cartesian.Command using (module Once)
open import Cartesian.Grafting using (module Build)
open import Cartesian.Sequencing using (module For)
open import Cartesian.Traces using (module Trees)
open import Cartesian.Leaves using (module Control)
open import Cartesian.Container using (IsSet)
open import Cartesian.Higher using (encode; decode)
open import Task.Tree using (Signature; Command; Reply)
open import PathRules using (Rules)

private
  variable
    J : Set
    h i j : Level

weaken : (Γ : Type J h) (A : Family Γ i) → Family Γ j → Family (sum Γ A) j
weaken Γ A B = (fst B ∘ fst) , λ α z u → snd B α (fst z) (fst u)

module Effect (M : Rules) (S : Signature) (s : IsSet (Command S)) where
  open Runtime M S s using (arrow; protected; module With)
  open Control M S s using (TreeOf; module Colour; module Change)
  open Build M S s using (pure; immediate; graft; computes; module PairOf)
  open For M S s using (now; bind)
  open Trees M S s using (Program; module Map)

  Body : (Γ : Type J h) → Family Γ i → Set (h ⊔ i)
  Body Γ A = Term Γ (protected Γ A)
  unit : (Γ : Type J h) (A : Family Γ i) → Term Γ A → Body Γ A
  unit Γ A (f , k) = (λ z → pure (f z)) , λ α z u _ → k α z u

  promote : (A : Type J i) (D : Family A j) → El (product A D) → El (arrow A D)
  promote = unit

  module AtEnv {J h i} (Γ : Type J h) (A : Family Γ i) (γ : El Γ) where
    Result = El (specialize Γ A γ)
    pack : Body Γ A → TreeOf Result
    pack b = encode (With.Given.pack Γ A γ) (evaluate Γ (protected Γ A) b γ)
    run : Body Γ A → Program Result
    run b = encode (With.Given.representation Γ A γ) (evaluate Γ (protected Γ A) b γ)
    unit-law : ∀ a → run (unit Γ A a) ≡ now (evaluate Γ A a γ)
    unit-law a = immediate (evaluate Γ A a γ)

  module Request {J h i} (Γ : Type J h) (A : Family Γ i) (c : fst Γ → Command S)
    (k : ∀ z → Reply S (c z) → fst A z)
    (v : ∀ α z u r → fst (snd A α z u (k z r))) where
    open Once M S s using (reply; module Labels)
    open For M S s using () renaming (ask to send)
    issue : Body Γ A
    fst issue z = Labels.labelled (fst A z) (c z) (k z)
    snd issue α z u l = v α z u (reply (c z) l)

    value : (γ : El Γ) → Reply S (c (fst γ)) → El (specialize Γ A γ)
    value (z , u) r = k z r , λ α → v α z (u α) r
    issued : ∀ γ → AtEnv.run Γ A γ issue ≡ send (c (fst γ)) (now ∘ value γ)
    issued γ = Labels.computes (El (specialize Γ A γ)) (c (fst γ)) (value γ)

  module Over {J h i} (Γ : Type J h) (A : Family Γ i) where
    ΓA = sum Γ A
    open Scope Γ A using (pair)
    module Then {j} (B : Family Γ j) where
      module K = Scope.Runtime Γ A (weaken Γ A B) M S s using (arrow; abstraction; module AtEnv)
      marks : ∀ α z u (a : TreeOf (fst A z)) k → fst (snd (protected Γ A) α z u a) →
        fst (snd K.arrow α z u k) → fst (snd (protected Γ B) α z u (graft a k))
      marks α z u a k b v l = v (snd a (fst p)) (b (fst p)) (snd p)
        where p = PairOf.source (fst a) (λ r → fst (k (snd a r))) l

      -- k is a runtime arrow ordinary callers may store.
      seq : Body Γ A → Term Γ K.arrow → Body Γ B
      fst (seq a k) z = graft (fst a z) (fst k z)
      snd (seq a k) α z u = marks α z u (fst a z) (fst k z) (snd a α z u) (snd k α z u)

      module Run (γ : El Γ) where
        module Input = AtEnv Γ A γ using (run; pack)
        module Output = AtEnv Γ B γ using (run)
        open K.AtEnv γ using (call)
        sequences : ∀ a k → Output.run (seq a k) ≡ bind (Input.run a) (call k)
        sequences a k = computes (Input.pack a) (λ x →
          AtEnv.pack ΓA (weaken Γ A B) (pair γ x) (decode K.abstraction k))

    module Dependent {j} (D : Family ΓA j) where
      module K = Scope.Runtime Γ A D M S s using (arrow; module AtEnv)
      module Pure = Scope.Over Γ A D using (at-env; Π)
      -- Preserve x together with a value of D(x). This is the
      -- dependent sequencing rule even when D has no global value.
      result : Family Γ (i ⊔ j)
      result = (λ z → Σ (fst A z) λ x → fst D (z , x)) ,
        λ α z u p → paired (snd A α z u (fst p)) (λ y → snd D α (z , fst p) (u , y) (snd p))

      specializes : ∀ γ → specialize Γ result γ ≡ sum (specialize Γ A γ) (Pure.at-env γ)
      specializes γ = refl

      module B = Then result using (module K; seq; marks; module Run)
      retain : ∀ z → fst K.arrow z → fst B.K.arrow z
      retain z k x = fst (k x) , λ l → x , snd (k x) l
      label : ∀ α z u k → fst (snd K.arrow α z u k) → fst (snd B.K.arrow α z u (retain z k))
      label α z u k h x y l = y , h x y l
      remember : Term Γ K.arrow → Term Γ B.K.arrow
      fst (remember k) z = retain z (fst k z)
      snd (remember k) α z u = label α z u (fst k z) (snd k α z u)
      save : Body Γ A → Term Γ K.arrow → Body Γ result
      save a k = B.seq a (remember k)

      accepts-pure : Term Γ Pure.Π → Term Γ K.arrow
      accepts-pure (f , k) = (λ z x → pure (f z x)) , λ α z u x y _ → k α z u x y

      module Run (γ : El Γ) where
        module Function = K.AtEnv γ using (call; module F)
        module Continue = B.K.AtEnv γ using (call)
        module Input = AtEnv Γ A γ using (run; Result)
        module Output = AtEnv Γ result γ using (run; Result)
        R : Input.Result → Set j
        R x = El (specialize ΓA D (pair γ x))
        join : (x : Input.Result) → R x → Output.Result
        join (a , u) (b , v) = (a , b) , λ α → u α , v α
        executes : ∀ f x → Function.call (accepts-pure f) x ≡
          now (evaluate (specialize Γ A γ) (Pure.at-env γ) (evaluate Γ Pure.Π f γ) x)
        executes f x = immediate (evaluate (specialize Γ A γ) (Pure.at-env γ) (evaluate Γ Pure.Π f γ) x)
        keeps : ∀ k x → Continue.call (remember k) x ≡ Map.lift (join x) (Function.call k x)
        keeps k x = sym (Change.map-write (join x)
          (encode (Function.F.Given.pack x)
            (evaluate (specialize Γ A γ) (protected (specialize Γ A γ) (Pure.at-env γ)) (evaluate Γ K.arrow k γ) x)))
        sequence : ∀ a k → Output.run (save a k) ≡
          bind (Input.run a) (λ x → Map.lift (join x) (Function.call k x))
        sequence a k = trans (B.Run.sequences γ a (remember k))
          (cong (bind (Input.run a)) (PathRules.Derived.funext M (keeps k)))

  module ChangeOf {J I h i k} (δ : I → J) (Γ : Type J h) (Δ : Type I k)
       (σ : Hom (forget Δ) (forget (pull δ Γ))) (A : Family Γ i) where
    open Reindex δ Γ Δ σ using (term; family; under)
    change : ∀ {j} (B : Family Γ j) → Body Γ B → Body Δ (family B)
    change B = term (protected Γ B)
    returns : ∀ a → change A (unit Γ A a) ≡ unit Δ (family A) (term A a)
    returns a = refl

    module Seq {j} (B : Family Γ j) where
      module Old = Over.Then Γ A B using (seq; module K)
      module New = Over.Then Δ (family A) (family B) using (seq; module K)
      substitute : ∀ a f → change B (Old.seq a f) ≡ New.seq (change A a) (term Old.K.arrow f)
      substitute a f = refl

    module Save {j} (D : Family (sum Γ A) j) where
      D′ = Reindex.family δ (sum Γ A) (sum Δ (family A)) (under A) D
      module Old = Over.Dependent Γ A D using (save; result; accepts-pure; module Pure; module K)
      module New = Over.Dependent Δ (family A) D′ using (save; accepts-pure)
      substitute : ∀ a f → change Old.result (Old.save a f) ≡ New.save (change A a) (term Old.K.arrow f)
      substitute a f = refl
      promote-at : ∀ g → term Old.K.arrow (Old.accepts-pure g) ≡ New.accepts-pure (term Old.Pure.Π g)
      promote-at g = refl
