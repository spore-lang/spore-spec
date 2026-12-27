{-# OPTIONS --safe --without-K #-}

-- Two simultaneous interpretations in the same Type hierarchy.
-- Dimension and term substitution preserve the comparison. The
-- pure arrow quantifies over related arguments. The protected
-- result of a runtime call never exposes a pure observation.
module Cartesian.Paired where

open import Foundation
open import Cartesian.Container using (IsSet)
open import Cartesian.Pointed using (Type; Family; Unit; star; El; U; specialize; sum; product; module Runtime)
import Cartesian.Pointed as P
import Cartesian.Relations as Rel
open import Cartesian.Faces using (Dim; Cof; _·_; act-dim; restrict)
open import Cartesian.OpenProducts using (Term; evaluate; module Scope; module Reindex)
open import Cartesian.OpenTerms using (module RulesAt)
open import Cartesian.Decision using (Decide)
open import Cartesian.ProbeTypes using (module Model)
open import Cartesian.Axis using (module Display)
open import Cartesian.Higher using (Iso; iso; encode; decode)
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules)

private
  variable
    J : Set
    h i j : Level

record Pair (J : Set) (i : Level) : Set (lsuc i) where
  constructor pair
  field
    left right : Type J i
    relates : Rel.Rel (fst left) (fst right)
open Pair public

record Value (A : Pair J i) : Set i where
  constructor together
  field
    first : El (left A)
    second : El (right A)
    holds : relates A (fst first) (fst second)
open Value public

universe : ∀ J i → Pair J (lsuc i)
universe J i = pair (U J i) (U J i) Rel.Rel
classifies : ∀ J i → Iso (Value (universe J i)) (Pair J i)
classifies J i = iso (λ v → pair (first v) (second v) (holds v))
  (λ A → together (left A) (right A) (relates A)) (λ _ → refl) (λ _ → refl)

record FamilyAt (Γ : Pair J h) (i : Level) : Set (h ⊔ lsuc i) where
  constructor family
  field
    L : Family (left Γ) i
    R : Family (right Γ) i
    D : Rel.Displayed (relates Γ) (fst L) (fst R)
open FamilyAt public

record Section (Γ : Pair J h) (A : FamilyAt Γ i) : Set (h ⊔ i) where
  constructor section
  field
    l : Term (left Γ) (L A)
    r : Term (right Γ) (R A)
    preserves : Rel.product (relates Γ) (D A) (fst l) (fst r)
open Section public

fibre : (Γ : Pair J h) → FamilyAt Γ i → Value Γ → Pair J i
fibre Γ A γ = pair (specialize (left Γ) (L A) (first γ))
  (specialize (right Γ) (R A) (second γ)) (D A _ _ (holds γ))
at : ∀ (Γ : Pair J h) (A : FamilyAt Γ i) → Section Γ A → ∀ γ → Value (fibre Γ A γ)
at Γ A t γ = together (evaluate (left Γ) (L A) (l t) (first γ))
  (evaluate (right Γ) (R A) (r t) (second γ)) (preserves t _ _ (holds γ))

constant : (Γ : Pair J h) → Pair J i → FamilyAt Γ i
constant Γ A = family ((λ _ → fst (left A)) , (λ α _ _ → snd (left A) α))
  ((λ _ → fst (right A)) , (λ α _ _ → snd (right A) α)) (λ _ _ _ → relates A)

families : ∀ (Γ : Pair J h) i → Iso (Section Γ (constant Γ (universe _ i))) (FamilyAt Γ i)
families Γ i = iso (λ t → family (l t) (r t) (preserves t))
  (λ A → section (L A) (R A) (D A)) (λ _ → refl) (λ _ → refl)

extend : (Γ : Pair J h) → FamilyAt Γ i → Pair J (h ⊔ i)
extend Γ A = pair (sum (left Γ) (L A)) (sum (right Γ) (R A)) (Rel.sum (relates Γ) (D A))

Π : (A : Pair J h) → FamilyAt A i → Pair J (h ⊔ i)
Π A B = pair (product (left A) (L B)) (product (right A) (R B)) (Rel.product (relates A) (D B))

module Products {J h i j} (Γ : Pair J h) (A : FamilyAt Γ i) (B : FamilyAt (extend Γ A) j) where
  module First = Scope.Over (left Γ) (L A) (L B) using (Π; abstract-pure)
  module Second = Scope.Over (right Γ) (R A) (R B) using (Π; abstract-pure)
  functions : FamilyAt Γ (i ⊔ j)
  functions = family First.Π Second.Π λ x y p f g →
    ∀ a b (q : D A x y p a b) → D B (x , a) (y , b) (p , q) (f a) (g b)
  module AtValue (γ : Value Γ) where
    Input = fibre Γ A γ
    Output : FamilyAt Input j
    L Output = Scope.Over.at-env (left Γ) (L A) (L B) (first γ)
    R Output = Scope.Over.at-env (right Γ) (R A) (R B) (second γ)
    D Output x y e = D B (fst (first γ) , x) (fst (second γ) , y) (holds γ , e)
    specializes : fibre Γ functions γ ≡ Π Input Output
    specializes = refl

  abstracts : Iso (Section (extend Γ A) B) (Section Γ functions)
  encode abstracts t = section (encode First.abstract-pure (l t)) (encode Second.abstract-pure (r t))
    (λ x y p a b q → preserves t (x , a) (y , b) (p , q))
  decode abstracts f = section (decode First.abstract-pure (l f)) (decode Second.abstract-pure (r f))
    (λ x y p → preserves f (fst x) (fst y) (fst p) (snd x) (snd y) (snd p))
  Iso.back abstracts t = refl
  Iso.forth abstracts t = refl

module Effect (M : Rules) (S : Signature) (s : IsSet (Command S)) where
  open Runtime M S s using (protected)
  -- This is the comparison at the protected result. It makes
  -- no claim of equality between the two execution records.
  hidden : (A : Pair J h) → FamilyAt A i → FamilyAt A i
  hidden {i = i} A B = family (protected (left A) (L B)) (protected (right A) (R B))
    (λ _ _ _ _ _ → Unit i)

  arrow : (A : Pair J h) → FamilyAt A i → Pair J (h ⊔ i)
  arrow A B = Π A (hidden A B)
  indistinguishable : (A : Pair J h) (B : FamilyAt A i) → ∀ f g → relates (arrow A B) f g
  indistinguishable A B f g x y p = star

  module Open {J h i j} (Γ : Pair J h) (A : FamilyAt Γ i) (B : FamilyAt (extend Γ A) j) where
    body = hidden (extend Γ A) B
    open Products Γ A body public using (functions; abstracts)
    protect : Term (left (extend Γ A)) (L body) →
              Term (right (extend Γ A)) (R body) → Section (extend Γ A) body
    protect x y = section x y (λ _ _ _ → star)

pull : ∀ {J K i} → (K → J) → Pair J i → Pair K i
pull δ A = pair (P.pull δ (left A)) (P.pull δ (right A)) (relates A)
pull-family : ∀ {J K h i} (δ : K → J) (Γ : Pair J h) → FamilyAt Γ i → FamilyAt (pull δ Γ) i
pull-family δ Γ A = family (P.pull-family δ (left Γ) (L A)) (P.pull-family δ (right Γ) (R A)) (D A)

module Change {J K h i j} (δ : K → J) (Γ : Pair J h) (Δ : Pair K j)
              (σ : Value (Π Δ (constant Δ (pull δ Γ)))) (A : FamilyAt Γ i) where
  module First = Reindex δ (left Γ) (left Δ) (first σ) using (family; term; under)
  module Second = Reindex δ (right Γ) (right Δ) (second σ) using (family; term; under)
  reindex : FamilyAt Δ i
  reindex = family (First.family (L A)) (Second.family (R A))
    (λ x y p → D A _ _ (holds σ x y p))

  change : Section Γ A → Section Δ reindex
  change t = section (First.term (L A) (l t)) (Second.term (R A) (r t))
    (λ x y p → preserves t _ _ (holds σ x y p))

  under : Value (Π (extend Δ reindex) (constant (extend Δ reindex) (pull δ (extend Γ A))))
  under = together (First.under (L A)) (Second.under (R A))
    (λ x y p → holds σ _ _ (fst p) , snd p)

-- Every open box has the same shared comparison as its cap.
-- The two sides can make independent choices of witnesses, with
-- unrelated marks. This also includes the universe itself.
module Filling (M : Rules) {V} (eq : Decide V) {X h i}
    (Γ : Pair (Model.Env M eq X) h)
    (A : FamilyAt (pull {K = Display.Place M eq X} fst Γ) i) where
  open Model M eq using (Env)
  open Display M eq using (Place)
  Γ⁺ = pull {K = Place X} fst Γ
  module Left = RulesAt.Context M eq (left Γ) (L A) using (axis; module Box)
  module Right = RulesAt.Context M eq (right Γ) (R A) using (axis; module Box)
  line : Dim X → FamilyAt Γ i
  line t = family (Left.axis t) (Right.axis t) (D A)
  Whole = Section Γ⁺ A
  value : Whole → ∀ t → Section Γ (line t)
  value c t = section (RulesAt.Context.value M eq (left Γ) (L A) (l c) t)
    (RulesAt.Context.value M eq (right Γ) (R A) (r c) t) (preserves c)

  module Given (s : Dim X) (φ : Cof X) (a : Section Γ (line s))
      (p : Left.Box.Walls s φ (l a)) (q : Right.Box.Walls s φ (r a)) where
    fill : Whole
    fill = section (Left.Box.fill s φ (l a) p) (Right.Box.fill s φ (r a) q) (preserves a)

    -- Merely equating two proof fields is not needed. The proof
    -- field itself, including all its higher data, is reused.
    same : value fill s ≡ a
    same = cong₂ (λ x y → section (fst (l a) , x) (fst (r a) , y) (preserves a))
      (Left.Box.same-marks s φ (l a) p) (Right.Box.same-marks s φ (r a) q)

    module Again {Y j} (δ : X → Dim Y) (Δ : Pair (Env Y) j)
                 (σ : Value (Π Δ (constant Δ (pull (λ ρ → ρ · δ) Γ)))) where
      Δ⁺ = pull {K = Place Y} fst Δ
      rename = Display.rename M eq δ
      σ⁺ : Value (Π Δ⁺ (constant Δ⁺ (pull rename Γ⁺)))
      σ⁺ = together (fst (first σ) , λ k → snd (first σ) (fst k))
        (fst (second σ) , λ k → snd (second σ) (fst k)) (holds σ)
      module C = Change rename Γ⁺ Δ⁺ σ⁺ A using (reindex; change)
      module One = RulesAt.Change.AtBox M eq (left Γ) (L A) δ (left Δ) (first σ) s φ (l a)
        using (cap; module New; module Recompute)
      module Two = RulesAt.Change.AtBox M eq (right Γ) (R A) δ (right Δ) (second σ) s φ (r a)
        using (cap; module New; module Recompute)
      result : Section Δ⁺ C.reindex
      result = section (One.New.fill (One.Recompute.walls p)) (Two.New.fill (Two.Recompute.walls q))
        (λ x y w → preserves a _ _ (holds σ x y w))
      stable : C.change fill ≡ result
      stable = cong₂ (λ v w → section (fst One.cap , v) (fst Two.cap , w) (preserves result))
        (One.Recompute.stable-marks p) (Two.Recompute.stable-marks q)
