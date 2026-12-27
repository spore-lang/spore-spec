{-# OPTIONS --safe --without-K #-}

-- Operations used to interpret observer syntax. Variables to be
-- substituted into a type are always ordinary sections.
module Cartesian.ObserverOperations where

open import Foundation
open import Cartesian.Paired
open import Cartesian.Isolation using (discrete)
open import Cartesian.CallOrder using (module Extra)
open import Cartesian.Relations using (Rel)
open import Cartesian.Container using (IsSet)
open import Cartesian.OpenProducts using (Term)
open import Cartesian.Higher using (encode; decode)
import Cartesian.Graded as G
import Cartesian.Pointed as T
import Cartesian.ProtectedTerms as E
open import Task.Tree using (Signature; Command; Reply)
open import Purity.Lattice using (Purity; pure; runtime)
open import PathRules using (Rules)

private
  variable
    h i j : Level
    J : Set

module AtContext (Γ : Pair J h) where
  base : Set → FamilyAt Γ lzero
  base X = constant Γ (discrete X J)
  literal : ∀ {X} → X → Section Γ (base X)
  literal x = section ((λ _ → x) , λ _ _ _ → tt) ((λ _ → x) , λ _ _ _ → tt) (λ _ _ _ → refl)
  map-atom : ∀ {X Y} → (X → Y) → Section Γ (base X) → Section Γ (base Y)
  map-atom f a = section ((f ∘ fst (l a)) , λ _ _ _ → tt) ((f ∘ fst (r a)) , λ _ _ _ → tt)
    (λ x y p → cong f (preserves a x y p))

  private
    pick : {X : Set i} → Bool → X → X → X
    pick true a _ = a
    pick false _ b = b

    branch : ∀ {i} {Δ : T.Type J h} (A : T.Family Δ i) (b : fst Δ → Bool) →
             Term Δ A → Term Δ A → Term Δ A
    fst (branch A b a c) x = pick (b x) (fst a x) (fst c x)
    snd (branch A b a c) α x u with b x
    ... | true = snd a α x u
    ... | false = snd c α x u

    compatible : ∀ {X Y : Set i} (R : Rel X Y) {a b} → a ≡ b →
                 ∀ {x y z w} → R x y → R z w → R (pick a x z) (pick b y w)
    compatible R {true} refl x _ = x
    compatible R {false} refl _ y = y

  choose : (A : FamilyAt Γ i) → Section Γ (base Bool) → Section Γ A → Section Γ A → Section Γ A
  l (choose A b a c) = branch {Δ = left Γ} (L A) (fst (l b)) (l a) (l c)
  r (choose A b a c) = branch {Δ = right Γ} (R A) (fst (r b)) (r a) (r c)
  preserves (choose A b a c) x y p =
    compatible (D A x y p) (preserves b x y p) (preserves a x y p) (preserves c x y p)

module For (M : Rules) (S : Signature) (s : IsSet (Command S)) where
  open G.For M S s using (Body; module Over; module Chain; module ChangeOf)
  open E.Effect M S s using (module Request)
  open T.Runtime M S s using (module With)

  diverge : (Γ : Pair J h) (A : FamilyAt Γ i) → Body runtime Γ A
  diverge Γ A = section (With.silent (left Γ) (L A)) (With.silent (right Γ) (R A)) (λ _ _ _ → T.star)

  ask : (Γ : Pair J h) (c : Command S) → Body runtime Γ (AtContext.base Γ (Reply S c))
  l (ask Γ c) = Request.issue (left Γ) (L (AtContext.base Γ (Reply S c)))
    (λ _ → c) (λ _ r → r) (λ _ _ _ _ → tt)
  r (ask Γ c) = Request.issue (right Γ) (R (AtContext.base Γ (Reply S c)))
    (λ _ → c) (λ _ r → r) (λ _ _ _ _ → tt)
  preserves (ask Γ c) _ _ _ = T.star

  module OverInput {J h i j} (Γ : Pair J h) (A : FamilyAt Γ i) (B : FamilyAt (extend Γ A) j) where
    open Extra Γ A using (insert)
    open Chain Γ A B using (result)
    open Over.With Γ A B using (Arrow; abstracts)
    after : Section Γ A → FamilyAt Γ j
    after a = Change.reindex id (extend Γ A) Γ (insert a) B

    app : ∀ t → Section Γ (Arrow t) → (a : Section Γ A) → Body t Γ (after a)
    app t f a = ChangeOf.Input.body id (extend Γ A) Γ (insert a) B t (decode (abstracts t) f)

    pack : (a : Section Γ A) → Section Γ (after a) → Section Γ result
    l (pack a b) = (λ x → fst (l a) x , fst (l b) x) , λ α x u → snd (l a) α x u , snd (l b) α x u
    r (pack a b) = (λ x → fst (r a) x , fst (r b) x) , λ α x u → snd (r a) α x u , snd (r b) α x u
    preserves (pack a b) x y p = preserves a x y p , preserves b x y p

    one : Section Γ result → Section Γ A
    l (one c) = (λ x → fst (fst (l c) x)) , λ α x u → fst (snd (l c) α x u)
    r (one c) = (λ x → fst (fst (r c) x)) , λ α x u → fst (snd (r c) α x u)
    preserves (one c) x y p = fst (preserves c x y p)
    two : (c : Section Γ result) → Section Γ (after (one c))
    l (two c) = (λ x → snd (fst (l c) x)) , λ α x u → snd (snd (l c) α x u)
    r (two c) = (λ x → snd (fst (r c) x)) , λ α x u → snd (snd (r c) α x u)
    preserves (two c) x y p = snd (preserves c x y p)

    β : ∀ t b a → app t (encode (abstracts t) b) a ≡
        ChangeOf.Input.body id (extend Γ A) Γ (insert a) B t b
    β t b a = cong (ChangeOf.Input.body id (extend Γ A) Γ (insert a) B t)
      (Cartesian.Higher.back (abstracts t) b)
    rebuild : ∀ c → pack (one c) (two c) ≡ c
    rebuild c = refl
