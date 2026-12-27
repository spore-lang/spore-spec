{-# OPTIONS --safe --without-K #-}

-- A shared space and extensions indexed by the result of probing
-- the environment. Both spaces may have arbitrary identity types.
module Cartesian.ProbeTypes where

open import Foundation
open import Cartesian.Faces using (Dim; var; act-dim; act-assoc; _·_)
open import Cartesian.Filling using (Box)
open import Cartesian.Uniform
open import Cartesian.Decision using (Decide)
open import Cartesian.Container using (IsSet)
open import Cartesian.ProbeSpace using (module Probes)
open import Cartesian.Anchored as Anchored using (Separates; Joint)
open import Cartesian.Bundle using (inject; module Sum; module Compare)
open import Cartesian.Cocycle using (module Boundary)
open import Cartesian.ReindexBundle using (module ChangeBase)
open import Cartesian.Higher using (Iso; iso; encode; decode)
open import Cartesian.Singular using (module Orders)
open import PathRules using (Rules; module Derived)
open Box

private
  variable
    i j k : Level
    X Y : Set

-- In particular J = the arity of all extensions, independent of
-- whether it is inhabited or has decidable equality.
Code : Set → (i : Level) → Set (lsuc i)
Code J i = Σ (Set i) λ Z → J → Z → Set i

-- Transport fixing one mark fixes all marks in that fibre.
-- Neither the space of tags nor the marks must be sets.
Based : ∀ {J} → Code J i → Set i
Based (Z , H) = ∀ α → Separates (H α) (H α)

from-set : ∀ {J} (A : Code J i) → IsSet (fst A) → Based A
from-set A s α z u x y e = cong snd (inject {A = λ a → snd A α a × snd A α a} s e)

Value : ∀ {J} → Code J i → Set i
Value (Z , H) = Σ Z λ z → ∀ α → H α z

-- Maps and families on the diagram with one common vertex.
-- They include the action on each extension over the shared map.
Hom : ∀ {J} → Code J i → Code J j → Set (i ⊔ j)
Hom (A , H) (B , K) = Σ (A → B) λ f → ∀ α x → H α x → K α (f x)

universe : ∀ J i → Code J (lsuc i)
universe J i = Set i , λ _ Z → Z → Set i

family : ∀ {J} → Code J i → (j : Level) → Set (i ⊔ lsuc j)
family {J = J} A j = Hom A (universe J j)

pi : ∀ {J} (A : Code J i) → family A j → Code J (i ⊔ j)
pi (A , H) (B , K) = ((x : A) → B x) , λ α f → ∀ x y → K α x y (f x)

BasedFamily : ∀ {J} (A : Code J i) → family A j → Set (i ⊔ j)
BasedFamily A (B , K) = ∀ α x y → Separates (K α x y) (K α x y)

based-pi : ∀ {J} (R : Rules) (A : Code J i) (D : family A j) → BasedFamily A D → Based (pi A D)
based-pi R A D s α g u x y e = Derived.funext R λ a → Derived.funext R λ h →
  s α a h (g a) (u a h) (x a h) (y a h)
    (cong (λ d → fst d a , fst (snd d) a h , snd (snd d) a h) e)

-- Abstraction and application at every parameter, with both
-- components of the body. No terminal-object-only beta rule.
Body : ∀ {J} → Code J k → (A : Code J i) → family A j → Set (i ⊔ j ⊔ k)
Body (Z , W) (A , H) (B , K) = Σ ((p : Z × A) → B (snd p)) λ f →
  ∀ α (p : Z × A) (q : W α (fst p) × H α (snd p)) → K α (snd p) (snd q) (f p)

adjunction : ∀ {J} (Z : Code J k) (A : Code J i) (D : family A j) →
             Iso (Body Z A D) (Hom Z (pi A D))
adjunction Z A D = iso
  (λ (f , k) → (λ z x → f (z , x)) , λ α z w x y → k α (z , x) (w , y))
  (λ (g , h) → (λ p → g (fst p) (snd p)) , λ α p q → h α (fst p) (fst q) (snd p) (snd q))
  (λ _ → refl) (λ _ → refl)

module Cells {J i j k} (Z : Code J k) (A : Code J i) (D : family A j) =
  Orders (adjunction Z A D)

module Model (R : Rules) {U} (eq : Decide U) where
  open Probes R eq public
  open Derived R using (funext)

  -- All the probes of ONE cube must use a common tag. A loop
  -- fixing this entire section must fix every such section. This
  -- can hold even when a single isolated reading has symmetries.
  Rows : ∀ {X} (A : Code (Env X) i) (w : World X) → fst A → Set i
  Rows A w z = ∀ ρ → snd A (at-probe w ρ) z

  AnchoredAt : ∀ {X} → Code (Env X) i → Set (lsuc lzero ⊔ i)
  AnchoredAt A = ∀ w → Separates (Rows A w) (Rows A w)

  pointwise : ∀ {X} (A : Code (Env X) i) → Based A → AnchoredAt A
  pointwise A s w z g x y e = funext λ ρ →
    s (at-probe w ρ) z (g ρ) (x ρ) (y ρ) (cong (λ a → fst a , fst (snd a) ρ , snd (snd a) ρ) e)

  module Realize {X i} (A : Code (Env X) i) where
    row : fst A → Env X → Set i
    row z α = snd A α z
    module Fibre z = Family (row z)
    module Bundle = Sum Fibre.line
    open Bundle using (total)
    object = total
    laws : Laws object
    laws = Bundle.laws Fibre.laws

    local-code : (w : World X) → Code (Query w) i
    local-code w = fst A , snd A ∘ at-probe w

    module Problem {r φ} (b : Tube object r φ) where
      open Bundle.Boundary b public using (Common; tag; parts; bottom; sides; start-tag)
      module Paths = Boundary R Fibre.line b
      open Paths public using (Coherent)
      whole : Common → Filler b
      whole = Bundle.Boundary.solve b Fibre.whole
      from-paths : Coherent → Filler b
      from-paths d = Paths.Along.whole d Fibre.whole
      necessary : Filler b → Common
      necessary = Bundle.Boundary.Given.necessary b R Fibre.laws

    module AllRows (s : AnchoredAt A) where
      module Law = Anchored.Bundle R Fibre.line Fibre.laws
      condition : Law.Condition
      condition w t u = s w

      common : ∀ {r φ} (b : Tube object r φ) → Problem.Common b
      common b = Law.Given.Solve.common b condition

      whole : Kan object
      whole = Law.whole condition Fibre.whole

      independent : ∀ {r φ} (b : Tube object r φ) p q w t →
        fill (Problem.whole b p) w t ≡ fill (Problem.whole b q) w t
      independent b = Law.Unique.independent condition Fibre.whole Fibre.stable b

    module Jointly (s : Based A) = AllRows (pointwise A s) using (common; whole; independent)

    automatic : IsSet (fst A) → Kan object
    automatic small = Jointly.whole (from-set A small)

    -- Sections supplied by a global value give coherent tubes
    -- even in the universe. Filling these tubes preserves the value.
    module Term (v : Value A) where
      z = fst v
      table : ∀ w → Fibre.Table z w
      table w ρ = snd v (at-probe w ρ)

      section : ∀ w t → El object w t
      section w t = z , table w

      private
        adjust : ∀ {α β} (p : α ≡ β) → subst (row z) p (snd v α) ≡ snd v β
        adjust refl = refl
        carries : ∀ {w u} (f : w ⇒ u) → Fibre.restrict-to z f (table w) ≡ table u
        carries f = funext λ ρ → adjust (sub-probe f ρ)

      moves : ∀ {w u} (f : w ⇒ u) {t s} (e : act-dim (ren f) t ≡ s) →
              res object f {t} e (section w t) ≡ section u s
      moves f e = cong (z ,_) (carries f)

      input : ∀ r φ → Tube object r φ
      cap (box (input r φ) w) = section w (start r w)
      wall (box (input r φ) w) t _ = section w t
      attach (box (input r φ) w) p = refl
      agree (box (input r φ) w) t p q = refl
      base-res (input r φ) f = cong (z ,_) (carries f)
      wall-res (input r φ) f e p q = cong (z ,_) (carries f)

      aligned : ∀ r φ → Problem.Common (input r φ)
      Sum.Boundary.tag (aligned r φ) = z
      cap (box (Sum.Boundary.parts (aligned r φ)) w) = table w
      wall (box (Sum.Boundary.parts (aligned r φ)) w) t _ = table w
      attach (box (Sum.Boundary.parts (aligned r φ)) w) p = refl
      agree (box (Sum.Boundary.parts (aligned r φ)) w) t p q = refl
      base-res (Sum.Boundary.parts (aligned r φ)) f = carries f
      wall-res (Sum.Boundary.parts (aligned r φ)) f e p q = carries f
      Sum.Boundary.bottom (aligned r φ) w = refl
      Sum.Boundary.sides (aligned r φ) w t p = refl

      module Run r φ where
        answer = Problem.whole (input r φ) (aligned r φ)
        private
          open Cartesian.Decision.Test eq using (active?)
          point : ∀ w t ρ → snd (fill answer w t) ρ ≡ table w ρ
          point w t ρ with active? φ (at-probe w ρ)
          ... | yes p = adjust (unit-at (at-probe w ρ))
          ... | no _ = refl
        retained : ∀ w t → fill answer w t ≡ section w t
        retained w t = cong (z ,_) (funext (point w t))

  module Classifier {X} (i : Level) where
    module Type = Realize {X} (universe (Env X) i) using (object; module Term)
    open Type using (object)
    module Global (A : Code (Env X) i) = Type.Term A

    classify : Code (Env X) i → ∀ w t → El object w t
    classify = Global.section

    computes : ∀ A w t → Value (classify A w t) ≡ El (Realize.object A) w t
    computes A w t = refl

    natural-code : ∀ A {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u) →
      res object f {t} e (classify A w t) ≡ classify A v u
    natural-code = Global.moves

  pull-code : (δ : X → Dim Y) → Code (Env X) i → Code (Env Y) i
  pull-code δ (Z , H) = Z , λ α → H (α · δ)

  composite : (δ : X → Dim Y) → ∀ {Z} (σ : Y → Dim Z) (A : Code (Env X) i) →
              pull-code σ (pull-code δ A) ≡ pull-code (σ · δ) A
  composite δ σ (Z , H) = cong (Z ,_) (funext λ ρ → cong H (funext λ x → sym (act-assoc ρ σ (δ x))))

  localizes : (δ : X → Dim Y) (A : Code (Env X) i) → AnchoredAt A → AnchoredAt (pull-code δ A)
  localizes δ A s w = subst (λ B → Separates B B) (sym rows) (s (pull δ w))
    where
      rows : Rows (pull-code δ A) w ≡ Rows A (pull δ w)
      rows = funext λ z → cong (λ G → ∀ ρ → G ρ z)
        (funext λ ρ → cong (snd A) (funext λ x → sym (act-assoc ρ (env w) (δ x))))

  module Reindex {X Y i} (δ : X → Dim Y) (A : Code (Env X) i) where
    module P = Realize A using (object; row; automatic; module Fibre; module Problem; module AllRows)
    module Q = Realize (pull-code δ A) using (object; row; automatic; module Fibre; module Problem; module AllRows)
    module Row z = ChangeOf δ (P.row z) (Q.row z) (λ _ → id) using (square; conversion; align; uniform)
    module Base = ChangeBase R δ P.Fibre.line Q.Fibre.line Row.conversion (λ z f _ → Row.square z f)
      using (conversion; square; module Tubes; module C; module Pulling)
    open Base public using (conversion; square; module Tubes; module C; module Pulling)
    module Stable = C.Check P.Fibre.whole Q.Fibre.whole Row.uniform
    open Stable public using (Related; preserves)

    -- Normalize the original and reindexed tubes independently.
    -- The target compares with the new generic cap, whose first
    -- projection can differ from the original choice.
    module Recompute {r φ} (b : Tube P.object r φ) (d : P.Problem.Coherent b) =
      Pulling.Stable.Recompute b P.Fibre.whole Q.Fibre.whole Row.uniform d

    -- Pull the *evidence* along with the tube. No set hypothesis
    -- and no choice of a new common tag after substitution.
    module Matched {r φ} {b : Tube P.object r φ} {c}
                   (m : Matches conversion b c) (p : P.Problem.Common b) where
      open P.Problem b using (tag; parts; bottom; sides)
      z = tag p
      module Piece = ChangeTube δ (Row.conversion z) (λ f _ → Row.square z f) using (tube; match)
      pulled : Q.Problem.Common c
      Sum.Boundary.tag pulled = z
      Sum.Boundary.parts pulled = Piece.tube r (parts p)
      Sum.Boundary.bottom pulled w = trans
        (cong (apply conversion w (source (sub δ) r w)) (bottom p (pull δ w))) (caps m w)
      Sum.Boundary.sides pulled w t h =
        let l = Pull.original {A = P.object} δ φ w h
        in trans (cong (apply conversion w {t} refl) (sides p (pull δ w) t l)) (walls m w {t} refl l h)

      related : Related p pulled
      Compare.Check.path related = refl
      Compare.Check.data-at related = Piece.match (parts p)

      compare : ∀ w {t u} (e : t ≡ u) → apply conversion w e (fill (P.Problem.whole b p) (pull δ w) t)
                                     ≡ fill (Q.Problem.whole c pulled) w u
      compare = preserves p pulled related

      substitute : ∀ w t → apply conversion w {t} refl (fill (P.Problem.whole b p) (pull δ w) t)
                         ≡ fill (Q.Problem.whole c pulled) w t
      substitute w t = compare w {t} refl

      new-wall : ∀ w t h → apply conversion w {t} refl (fill (P.Problem.whole b p) (pull δ w) t)
                         ≡ wall (box c w) t h
      new-wall w t h = trans (substitute w t) (on-wall (Q.Problem.whole c pulled) w t h)

    module WithCommon {r φ} (b : Tube P.object r φ) (p : P.Problem.Common b) = Matched (Tubes.match b) p

    module Comparing (s : AnchoredAt A) (s′ : AnchoredAt (pull-code δ A)) where
      module L = P.AllRows s using (whole; common)
      module N = Q.AllRows s′ using (whole; common; independent)
      stable : Preserves conversion L.whole N.whole
      stable {b = b} {c} m w {t} {u} e =
        let p = L.common b
        in trans (Matched.compare m p w e) (N.independent c (Matched.pulled m p) (N.common c) w u)
      substitute = Tubes.substitute {L.whole} {N.whole} stable
      new-wall = Tubes.on-restricted-wall {L.whole} {N.whole} stable

    module AllRows (s : AnchoredAt A) = Comparing s (localizes δ A s)
    module Jointly (s : Based A) =
      Comparing (pointwise A s) (pointwise (pull-code δ A) (λ α → s (α · δ)))

    module Automatic (s : IsSet (fst A)) = Jointly (from-set A s)
    automatic : (s : IsSet (fst A)) → Preserves conversion (P.automatic s) (Q.automatic s)
    automatic = Automatic.stable

  module Codes {X Y} (i : Level) (δ : X → Dim Y) where
    module Old = Classifier {X} i using (classify)
    module New = Classifier {Y} i using (classify)
    module Via = Reindex δ (universe (Env X) i) using (conversion; module Row)
    stable : ∀ A w t →
      apply Via.conversion w {t} refl (Old.classify A (pull δ w) t) ≡ New.classify (pull-code δ A) w t
    stable (Z , H) w t = cong (Z ,_) (funext λ ρ → at (Via.Row.align Z w ρ))
      where
        at : ∀ {α β} (p : α ≡ β) → subst (λ _ → Z → Set i) p (H α) ≡ H β
        at refl = refl
