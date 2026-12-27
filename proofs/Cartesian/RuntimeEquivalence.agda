{-# OPTIONS --safe --without-K #-}

-- Which two independently given equivalences out of a runtime
-- arrow can be paired? The criterion concerns the whole space of
-- comparisons for each pair of targets, not its mere inhabitation.
module Cartesian.RuntimeEquivalence where

open import Foundation
open import Cartesian.Paired
open import Cartesian.PairedUnivalence using (maps; module Pred; module Types)
open import Cartesian.Isolation using (discrete)
open import Cartesian.Pointed using (El; Unit; star; module Runtime)
open import Cartesian.PointedEquality using (lift)
open import Cartesian.PointedEquiv using (Contr; IsEquiv; equiv; identity; path-to-equiv; module Props)
open import Cartesian.PointedGlue using (Univalence)
open import Cartesian.Higher using (Iso; iso; compose; encode)
open import Cartesian.RelatedEquiv using (module Law)
import Cartesian.RelatedUnivalence as Relations
open import Cartesian.PairedEquality using (module From)
open import Cartesian.Container using (IsSet)
open import Task.Tree using (Command; Signature)
open import PathRules using (Rules; module Derived)

private
  variable
    i j : Level
    J : Set

  transfer : {X : Set i} {Y : Set j} → Contr X → (f : X → Y) → IsEquiv f → Contr Y
  transfer (x , p) f e = f x , λ y →
    trans (cong f (p (fst (fst (e y))))) (snd (fst (e y)))

  between : {X : Set i} {Y : Set j} (a : Contr X) (b : Contr Y) →
            IsEquiv (λ (_ : X) → fst b)
  between a b = snd (equiv (iso (λ _ → fst b) (λ _ → fst a) (snd a) (snd b)))

ContractibleRelation : Pair J i → Set i
ContractibleRelation A = ∀ x y → Contr (relates A x y)

module Compare (M : Rules) (V : Set) {J i j} (A : Pair J i) (c : ContractibleRelation A)
               (B : Pair J j) where
  open Derived M using (funext)
  E = Pred.E V A B
  Source = relates A
  Target = relates B

  module Given (e : El (left E)) (d : El (right E)) where
    f = fst (fst e)
    g = fst (fst d)
    a = snd (fst e)
    b = snd (fst d)
    module Cases = Law.Maps M Source Target a b using (module Given)
    Witness = relates E (fst e) (fst d)

    necessary : Witness → ContractibleRelation B
    necessary (h , t) z w = push (fst (a z)) (fst (b w))
      where
        push : ∀ {z w} → (Σ _ λ x → f x ≡ z) → (Σ _ λ y → g y ≡ w) → Contr (Target z w)
        push (x , refl) (y , refl) = transfer (c x y) (h x y) (Cases.Given.observe h t x y)

    sufficient : ContractibleRelation B → Witness
    sufficient u = h , Cases.Given.build h (λ x y → between (c x y) (u (f x) (g y)))
      where h = λ x y _ → fst (u (f x) (g y))

    private
      unique : ∀ (a b : Witness) → a ≡ b
      unique (h , t) (k , v) = align k v (funext λ x → funext λ y → funext λ r →
        trans (sym (snd (u x y) (h x y r))) (snd (u x y) (k x y r)))
        where
          u = λ x y → necessary (h , t) (f x) (g y)
          align : ∀ k v → h ≡ k → _≡_ {A = Witness} (h , t) (k , v)
          align .h v refl = cong (h ,_) (Cases.Given.unique h t v)

    exact : Iso Witness (ContractibleRelation B)
    exact = iso necessary sufficient (λ e → unique _ e)
      (λ d → funext λ x → funext λ y → Props.unique M _ (d x y))

  -- The supplied equivalences keep their original local data.
  combine : El (left E) → El (right E) → ContractibleRelation B → Value E
  combine e d u = together e d (Given.sufficient e d u)
  condition : Value E → ContractibleRelation B
  condition p = Given.necessary (first p) (second p) (holds p)

module For (M : Rules) (V : Set) (S : Signature) (s : IsSet (Command S))
           {J i j} (A : Pair J i) (B : FamilyAt A j) where
  open Derived M using (funext)
  C = Effect.arrow M S s A B
  private
    singleton : ∀ {k} (x : Unit k) → star ≡ x
    singleton star = refl

  -- The closure space can have nontrivial paths. It is the space
  -- comparing two given implementations that contracts.
  arrow : ContractibleRelation C
  arrow f g = Effect.indistinguishable M S s A B f g ,
    λ h → funext λ x → funext λ y → funext λ r → singleton (h x y r)

  module Target {k} (Y : Pair J k) where
    open Compare M V C arrow Y public using (E; condition; combine; module Given)

    blind : Value E → ∀ X (k : Value (maps Y (discrete X J))) (a b : El (left Y)) →
            fst (first k) (fst a) ≡ fst (first k) (fst b)
    blind e X k a b = trans (agree a) (sym (agree b))
      where
        w = fst (fst (second e)) (fst (Runtime.With.silent M S s (right A) (R B)))
        agree : ∀ z → fst (first k) (fst z) ≡ fst (second k) w
        agree z = holds k (fst z) w (fst (condition e (fst z) w))

  private
    code : Pair J (i ⊔ j) → Value (universe J (i ⊔ j))
    code T = together (left T) (right T) (relates T)

  module Equal (u : Univalence (i ⊔ j)) (Y : Pair J (i ⊔ j)) where
    module U = Types M V u C Y using (P)
    open Target Y using (E; module Given)

    -- Keep the two individual type paths fixed, including their
    -- local readings. Classify just the data relating them.
    path : ∀ (p : El (left U.P)) (q : El (right U.P)) →
           Iso (relates U.P (fst p) (fst q)) (ContractibleRelation Y)
    path p q = compose (Relations.For.Change.classify M u (relates C) (relates Y) (fst p) (fst q))
      (Given.exact (lift (left E) (path-to-equiv (fst p))) (lift (right E) (path-to-equiv (fst q))))

    -- Id has different local computation. The comparison depends
    -- just on the two shared paths, so any local witnesses work.
    I = From.Id V (universe J (i ⊔ j)) (code C) (code Y)
    strict : ∀ (p : El (left I)) (q : El (right I)) →
             Iso (relates I (fst p) (fst q)) (ContractibleRelation Y)
    strict p q = path (lift (left U.P) (fst p)) (lift (right U.P) (fst q))

  -- A positive instance with real equivalences on both sides.
  self : Value (Target.E C)
  self = Target.combine C (lift (left (Target.E C)) (identity _))
    (lift (right (Target.E C)) (identity _)) arrow

  -- Change only the comparison. Both individual equivalences
  -- still exist. Every pair of values is still related.
  module Counterexample (X : Set (i ⊔ j)) (x y : X) (different : ¬ (x ≡ y)) where
    Y = pair (left C) (right C) (λ _ _ → X)
    w = Runtime.With.silent M S s (right A) (R B)
    v = Runtime.With.silent M S s (left A) (L B)

    blind : ∀ Z (k : Value (maps Y (discrete Z J))) (a b : El (left Y)) →
            fst (first k) (fst a) ≡ fst (first k) (fst b)
    blind Z k a b = trans (holds k (fst a) (fst w) x) (sym (holds k (fst b) (fst w) y))

    fails : ¬ ContractibleRelation Y
    fails c = different (trans (sym (d x)) (d y))
      where d = snd (c (fst v) (fst w))

    separate : El (left (Target.E Y)) × El (right (Target.E Y))
    separate = first self , second self

    no-equivalence : ¬ Value (Target.E Y)
    no-equivalence e = fails (Target.condition Y e)
    no-path : ∀ u → ¬ Value (Equal.U.P u Y)
    no-path u p = fails (encode (Equal.path u Y (first p) (second p)) (holds p))
    no-id : ∀ u → ¬ Value (Equal.I u Y)
    no-id u p = fails (encode (Equal.strict u Y (first p) (second p)) (holds p))
