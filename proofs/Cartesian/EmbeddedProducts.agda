{-# OPTIONS --safe --without-K #-}

-- The embedding is closed under actual codes for dependent sums,
-- pure products and runtime arrows, also when the argument is
-- itself represented nontrivially (e.g. by a protected product).
module Cartesian.EmbeddedProducts where

open import Foundation
open import Cartesian.Higher using (Iso; iso; encode; decode; back; forth; compose; rebase; module Fibre)
open import Cartesian.ConnectedLimit using (over) renaming (module Laws to Graph)
open import Cartesian.Pointed using (basepoint; Unit; star; reset)
import Cartesian.Pointed as P
open import Cartesian.Container using (IsSet)
open import Cartesian.Traces using (module Trees)
open import Cartesian.Leaves using (module Control)
import Cartesian.Embedding as Embed
import Cartesian.FamilySpace
open import Cartesian.Decision using (Decide)
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules; module Derived)

private
  variable
    i j k l : Level

-- Precomposition has a coherent inverse. Use the entire fibre
-- contraction in the second round trip, with its comparison path.
module Arguments (R : Rules) {i j k} {A : Set i} {B : Set j} (e : Iso A B) (D : B → Set k) where
  open Derived R using (funext)
  expand : (∀ x → D (encode e x)) → ∀ y → D y
  expand f y = subst D (forth e y) (f (decode e y))

  beta : ∀ f x → expand f (encode e x) ≡ f x
  beta f x = cong read (snd (F.coherent zero F.origin) (x , refl))
    where
      module F = Fibre e (encode e x)
      read : F.Choices → D (encode e x)
      read (z , p) = subst D p (f z)

  pi : Iso (∀ x → D (encode e x)) (∀ y → D y)
  encode pi = expand
  decode pi g x = g (encode e x)
  back pi f = funext (beta f)
  forth pi g = funext λ y → action (forth e y)
    where
      action : ∀ {x y} (p : x ≡ y) → subst D p (g x) ≡ g y
      action refl = refl

module For (R : Rules) {V} (eq : Decide V) {k} (I : Set k) (ends : Bool → I)
           (shrink : ∀ s → ends false ≡ s) where
  open Derived R using (funext)
  open Graph R using (each)
  open Embed.For R eq I ends shrink using (Image; code; shared; trivial)
  open Cartesian.FamilySpace.Space R I ends shrink using (Context)

  record Branch {X i j k′} {F : Context X → Set i}
      (A : Image F k′) (G : ∀ a → F a → Set j) (l : Level) :
      Set (k ⊔ i ⊔ j ⊔ k′ ⊔ lsuc l) where
    field
      family : ∀ a → P.Family (code A a) l
      labels : ∀ a x → Iso (fst (family a) x) (G a (encode (shared A a) x))
      contract : ∀ a α x u y h → basepoint (snd (family a) α x u y) ≡ h
  open Branch public

  module Over {X i j k′} {F : Context X → Set i} (A : Image F k′)
              (G : ∀ a → F a → Set j) where
    direct : Branch A G j
    family direct a = (G a ∘ encode (shared A a)) , λ _ _ _ _ → reset (Unit j) star
    labels direct a x = iso id id (λ _ → refl) (λ _ → refl)
    contract direct a α x u y star = refl

    module Given {l} (D : Branch A G l) where
      sum : Image (λ a → Σ (F a) (G a)) (k′ ⊔ l)
      code sum a = P.sum (code A a) (family D a)
      shared sum a = compose (over (labels D a)) (rebase (shared A a) (G a))
      trivial sum a α (x , y) (u , v) with u | trivial A a α x u
      ... | ._ | refl = cong (_ ,_) (contract D a α x _ y v)

      product : Image (λ a → ∀ x → G a x) (k′ ⊔ l)
      code product a = P.product (code A a) (family D a)
      shared product a = compose (each (labels D a)) (Arguments.pi R (shared A a) (G a))
      trivial product a α f u = funext λ x → funext λ t → contract D a α x t (f x) (u x t)

      beta : ∀ a g x → encode (shared product a) g (encode (shared A a) x) ≡
        encode (labels D a x) (g x)
      beta a g = Arguments.beta R (shared A a) (G a) (λ z → encode (labels D a z) (g z))

      module Runtime (S : Signature) (s : IsSet (Command S)) where
        open Trees R S s using (Program)
        open Control R S s using (module Colour)
        open P.Runtime R S s using () renaming (protected to protect)

        computational : Branch A (λ a x → Program (G a x)) l
        family computational a = protect (code A a) (family D a)
        labels computational a x = compose (over (λ _ → each (λ _ → labels D a x)))
          (iso (Colour.write _) (Colour.read _) (Colour.back-to-tree _) (Colour.back-to-program _))
        contract computational a α x u y h = funext λ b → contract D a α x u (snd y b) (h b)

  module Runtime (S : Signature) (s : IsSet (Command S)) {X i j k′ l}
      {F : Context X → Set i} (A : Image F k′)
      (G : ∀ a → F a → Set j) (D : Branch A G l) where
    open Trees R S s using (Program)
    open P.Runtime R S s using (arrow)
    open Over.Given.Runtime A G D S s using (computational)
    module Arrow = Over.Given A (λ a x → Program (G a x)) computational using (product; beta)
    representation : Image (λ a → ∀ x → Program (G a x)) (k′ ⊔ l)
    representation = Arrow.product
    actual : ∀ a → code representation a ≡ arrow (code A a) (family D a)
    actual a = refl

    beta : ∀ a g x → encode (shared representation a) g (encode (shared A a) x) ≡
      encode (labels computational a x) (g x)
    beta = Arrow.beta
