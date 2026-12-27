{-# OPTIONS --safe --cubical #-}

-- A computational check in Agda's De Morgan model. Keep this entry
-- separate so that Cubical.Everything still checks without Glue.
module Cubical.Glue where

open import Cubical.Identity
open import Cubical.Kernel using (module Bridge)
open import Cubical.Erasure using (Empty; no-path)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Cubical.Glue using
  (primGlue; prim^unglue; _≃_; isEquiv; equiv-proof; equivFun; pathToEquiv)
open import Agda.Builtin.Cubical.Equiv using (module Helpers)
open Helpers using (fiber; isContr)

private
  variable
    ℓ : Level
    A B : Set ℓ

identity : (A : Set ℓ) → A ≃ A
identity A .fst x = x
identity A .snd .equiv-proof y .fst = y , constant y
identity A .snd .equiv-proof y .snd (x , p) i = p (~ i) , λ j → p ((~ i) ∨ j)

to-path : A ≃ B → Path A B
to-path {A = A} {B} e i = primGlue B {φ = (~ i) ∨ i}
  (λ { (i = i0) → A ; (i = i1) → B })
  (λ { (i = i0) → e ; (i = i1) → identity B })

to-equiv : Path A B → A ≃ B
to-equiv p = pathToEquiv (λ i → p i)

-- Transport up to an intermediate coordinate, then project into B.
-- At 0 projection applies e. At 1 it returns the transported element.
-- This yields a path for arbitrary e, not a conversion rule.
compute : (e : A ≃ B) (x : A) → Path (equivFun (to-equiv (to-path e)) x) (equivFun e x)
compute {A = A} {B} e x j = project (~ j)
  where
    project : I → B
    project i = prim^unglue {A = B} {φ = (~ i) ∨ i}
      {T = λ { (i = i0) → A ; (i = i1) → B }}
      {e = λ { (i = i0) → e ; (i = i1) → identity B }}
      (primTransp (λ k → to-path e (i ∧ k)) (~ i) x)

-- A path of forward maps lifts to a path of equivalences. Only the
-- evidence of contractibility is unique. No UIP for the maps or paths.
private
  centers : (c d : isContr A) → Path c d
  centers (x , h) (y , k) i .fst = h y i
  centers (x , h) (y , k) i .snd z j = primHComp (λ t → λ where
      (i = i0) → h (h z j) t
      (i = i1) → h (k z j) t
      (j = i0) → h (h y i) t
      (j = i1) → h z t) x

equiv-unique : {f : A → B} (u v : isEquiv f) → Path u v
equiv-unique u v i .equiv-proof y = centers (equiv-proof u y) (equiv-proof v y) i

private
  lift : (e f : A ≃ B) → Path (equivFun e) (equivFun f) → Path e f
  lift (g , u) (h , v) p =
    path-induction (λ k _ → (w : isEquiv k) → Path (g , u) (k , w))
                   (λ w i → g , equiv-unique u w i) p v

round-equiv : (e : A ≃ B) → Path (to-equiv (to-path e)) e
round-equiv e = lift _ e (λ i x → compute e x i)

identity-path : (A : Set ℓ) → Path (identity A) (to-equiv (constant A))
identity-path A = lift _ _ (λ i x → primTransp (λ _ → A) (~ i) x)

private
  -- Grow a face carrying the identity equivalence until it covers
  -- the whole diagram. At that point Glue restricts to A everywhere.
  at-identity : (A : Set ℓ) → Path (to-path (identity A)) (constant A)
  at-identity A i j = primGlue A {φ = ((~ j) ∨ j) ∨ i}
    (λ _ → A) (λ _ → identity A)

  at-constant : (A : Set ℓ) → Path (to-path (to-equiv (constant A))) (constant A)
  at-constant A = path-transport (λ e → Path (to-path e) (constant A))
    (identity-path A) (at-identity A)

round-path : (p : Path A B) → Path (to-path (to-equiv p)) p
round-path {A = A} p = path-induction (λ _ q → Path (to-path (to-equiv q)) q)
                                      (at-constant A) p

-- Switching eliminators cannot erase a computationally relevant path.
via-id : (p : Path A B) (x : A) →
         Path (transport (λ X → X) (Bridge.path-to-id p) x)
              (path-transport (λ X → X) p x)
via-id {A = A} p x =
  path-transport (λ q → Path (transport (λ X → X) (Bridge.path-to-id p) x)
                              (path-transport (λ X → X) q x))
                 (Bridge.round-path p) (along (Bridge.path-to-id p))
  where
    along : ∀ {Y} (w : Id A Y) →
            Path (transport (λ X → X) w x)
                 (path-transport (λ X → X) (Bridge.id-to-path w) x)
    along refl i = path-transport-refl {a = A} (λ X → X) x (~ i)

flip : Bool → Bool
flip false = true
flip true = false

inverse : (b : Bool) → Path (flip (flip b)) b
inverse false = constant false
inverse true = constant true

negation : Bool ≃ Bool
negation .fst = flip
negation .snd .equiv-proof y .fst = flip y , inverse y
negation .snd .equiv-proof y .snd (x , p) =
  path-induction (λ z q → Path {A = fiber flip z} (flip z , inverse z) (x , q))
                 (at-flip x) p
  where
    at-flip : ∀ b → Path {A = fiber flip (flip b)}
               (flip (flip b) , inverse (flip b)) (b , constant (flip b))
    at-flip false = constant _
    at-flip true = constant _

-- Equal endpoint codes do not justify erasing this transport.
flip-true : Id (path-transport (λ X → X) (to-path negation) true) false
flip-true = refl

flip-false : Id (path-transport (λ X → X) (to-path negation) false) true
flip-false = refl

flip-via-id : Path (transport (λ X → X) (Bridge.path-to-id (to-path negation)) true) false
flip-via-id = via-id (to-path negation) true

-- Transport of true distinguishes two loops with identical endpoints.
distinct-loops : Path (constant Bool) (to-path negation) → Empty
distinct-loops q = no-path (λ j → path-transport (λ X → X) (q j) true)

-- The space of targets equipped with an equivalence from a
-- fixed source is contractible, with the actual identity as center.
Target : ∀ {j} → Set j → Set (lsuc j)
Target {j} X = Σ (Set j) (X ≃_)

single : ∀ {j} (X : Set j) (z : Target X) → Id (X , identity X) z
single X (Y , e) = Bridge.path-to-id (λ r → primHComp (λ t → λ where
    (r = i0) → X , identity-path X (~ t)
    (r = i1) → Y , round-equiv e t)
  (to-path e r , to-equiv (λ s → to-path e (r ∧ s))))
