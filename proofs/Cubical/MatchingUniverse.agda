{-# OPTIONS --safe --cubical #-}

-- Univalence of the matching universe, including the action of
-- transport on a complete matching boundary and on its extension.
module Cubical.MatchingUniverse where

open import Foundation
open import Cartesian.Higher using (Iso; iso; paths; compose; encode; decode; forth; module Identity)
open import Cartesian.Matching using (Frame; empty; layer; only; One; G; U; realize; Site; AtSite; El)
open import Cartesian.MatchingArrow using (module Universe)
open import Cubical.Kernel using (model; module Bridge)
open import Cubical.Glue using (identity; single; Target)
open import Agda.Builtin.Cubical.Glue using (_≃_)
open Bridge using (path-to-id; id-to-path; funext)

private
  variable
    i : Level

record System {i} (Code : Set (lsuc i)) (Value : Code → Set i) : Set (lsuc i) where
  field
    Equiv : Code → Code → Set i
    run : ∀ {X Y} → Equiv X Y → Value X → Value Y
    unit : ∀ X → Equiv X X
    trivial : ∀ X x → run (unit X) x ≡ x
    unique : ∀ X (z : Σ Code (Equiv X)) → (X , unit X) ≡ z

  paths-of : ∀ X Y → Iso (X ≡ Y) (Equiv X Y)
  paths-of X = Identity.code X (Equiv X) (unit X) (unique X)

  transport : ∀ {X Y} (q : X ≡ Y) x → subst Value q x ≡ run (encode (paths-of X Y) q) x
  transport {X} refl x = sym (trivial X x)
open System

plain : ∀ i → System (Set i) id
Equiv (plain i) X Y = X ≃ Y
run (plain i) e = fst e
unit (plain i) = identity
trivial (plain i) X x = refl
unique (plain i) = single

-- A displayed code may itself carry structure, for example a
-- chosen point. Both the code comparison and its action matter.
module Layer {i} {Code : Set (lsuc i)} {Value : Code → Set i} (S : System Code Value)
             (J : Set) {D : Set (lsuc i)} {V : D → Set i} (T : System D V) where
  Types = Σ Code λ X → J → Value X → D
  Values : Types → Set i
  Values (X , H) = Σ (Value X) λ x → ∀ u → V (H u x)

  -- The image of a boundary determines the fibre to compare.
  Related : Types → Types → Set i
  Related (X , H) (Y , K) = Σ (Equiv S X Y) λ e → ∀ u x → Equiv T (H u x) (K u (run S e x))

  carries : ∀ {A B} → Related A B → Values A → Values B
  carries (e , k) (x , h) = run S e x , λ u → run T (k u x) (h u)

  private
    over : ∀ {X} (H : J → Value X → D) {x y} → x ≡ y → ∀ u → Equiv T (H u y) (H u x)
    over H refl u = unit T _

    stay : ∀ {X} (H : J → Value X → D) {x y} (p : x ≡ y) h →
           _≡_ {A = Values (X , H)} (x , (λ u → run T (over H p u) (h u))) (y , h)
    stay H {x} refl h = cong (x ,_) (funext λ u → trivial T (H u x) (h u))

  same : ∀ T → Related T T
  same (X , H) = unit S X , λ u x → over H (trivial S X x) u

  normal : ∀ T x → carries {T} {T} (same T) x ≡ x
  normal (X , H) (x , h) = stay H (trivial S X x) h

  private
    module From (X : Code) (H : J → Value X → D) where
      Lower = Σ Code (Equiv S X)
      base : Lower
      base = X , unit S X
      Top : ∀ Y → (Value X → Value Y) → Set (lsuc i)
      Top Y f = Σ (J → Value Y → D) λ K → ∀ u x → Equiv T (H u x) (K u (f x))

      choice : ∀ (a b : Top X id) → a ≡ b
      choice a b = trans (sym (shrink a)) (shrink b)
        where
          shrink : (a : Top X id) → (H , (λ u x → unit T _)) ≡ a
          shrink (K , k) = path-to-id (λ r →
            (λ u x → fst (id-to-path (unique T (H u x) (K u x , k u x)) r)) ,
            (λ u x → snd (id-to-path (unique T (H u x) (K u x , k u x)) r)))

      Match : Lower → Set (lsuc i)
      Match (Y , e) = Top Y (run S e)
      Total = Σ Types (Related (X , H))

      combine : (b : Lower) → Match b → Total
      combine (Y , e) (K , k) = (Y , K) , e , k

      unique-top : ∀ (a b : Match base) → a ≡ b
      unique-top = subst (λ f → ∀ (a b : Top X f) → a ≡ b) (sym (funext (trivial S X))) choice

      contract : ∀ b → base ≡ b → (h : Match b) → ((X , H) , same (X , H)) ≡ combine b h
      contract .base refl h = cong (combine base) (unique-top (H , snd (same (X , H))) h)

      opaque
        singleton : (z : Total) → ((X , H) , same (X , H)) ≡ z
        singleton ((Y , K) , e , k) = contract (Y , e) (unique S X (Y , e)) (K , k)

  step : System Types Values
  Equiv step = Related
  run step {A} {B} = carries {A} {B}
  unit step = same
  trivial step = normal
  unique step (X , H) = From.singleton X H

module Extend {i} {Code : Set (lsuc i)} {Value : Code → Set i} (S : System Code Value)
              (J : Set) = Layer S J (plain i) using (step)

-- The base case has one diagram and one global element.
All : ∀ C i → System (G C (U C i)) (λ z → G C (realize C i z))
Equiv (All empty i) X Y = One i
run (All empty i) e x = only
unit (All empty i) X = only
trivial (All empty i) X x = refl
unique (All empty i) X z = refl
All (layer C J) i = Extend.step (All C i) J

module Local (i : Level) where
  -- A single top site is the singleton extension of the entire
  -- lower frame. Its code and its values both retain that boundary.
  module Top (C : Frame) {J : Set} (u : J) where
    S = All (layer C ⊤) i
    Codes = AtSite (layer C J) (U (layer C J) i) (inr u)
    V = El (layer C J) i (inr u)

    include : Iso Codes (G (layer C ⊤) (U (layer C ⊤) i))
    encode include (z , h) = z , λ _ → h
    decode include (z , h) = z , h tt
    Iso.back include T = refl
    forth include T = refl

    Code = encode include
    E : Codes → Codes → Set i
    E X Y = Equiv S (Code X) (Code Y)

    lift : (X : Codes) → Iso (V X) (G (layer C ⊤) (realize (layer C ⊤) i (Code X)))
    encode (lift X) (x , h) = x , λ _ → h
    decode (lift X) (x , h) = x , h tt
    Iso.back (lift X) _ = refl
    forth (lift X) _ = refl

    equivalence : ∀ X Y → Iso (X ≡ Y) (E X Y)
    equivalence X Y = compose (paths include X Y) (paths-of S (Code X) (Code Y))

    action : ∀ X Y → E X Y → V X → V Y
    action X Y e x = decode (lift Y) (run S e (encode (lift X) x))

    computes : ∀ X Y (p : X ≡ Y) x →
               subst V p x ≡ action X Y (encode (equivalence X Y) p) x
    computes X .X refl x = sym (cong (decode (lift X)) (trivial S (Code X) (encode (lift X) x)))

  -- Recurse to the layer in which the chosen site occurs.
  module AtFrame (C : Frame) (p : Site C) where
    Codes = AtSite C (U C i) p
    V = El C i p
  open AtFrame

  E : ∀ C p → Codes C p → Codes C p → Set i
  E empty ()
  E (layer C J) (inl p) = E C p
  E (layer C J) (inr u) = Top.E C u

  univalent : ∀ C p X Y → Iso (X ≡ Y) (E C p X Y)
  univalent empty ()
  univalent (layer C J) (inl p) = univalent C p
  univalent (layer C J) (inr u) = Top.equivalence C u

  action : ∀ C p X Y → E C p X Y → V C p X → V C p Y
  action empty ()
  action (layer C J) (inl p) = action C p
  action (layer C J) (inr u) = Top.action C u

  transport-at : ∀ C p X Y (q : X ≡ Y) x →
                 subst (V C p) q x ≡ action C p X Y (encode (univalent C p X Y) q) x
  transport-at empty ()
  transport-at (layer C J) (inl p) = transport-at C p
  transport-at (layer C J) (inr u) = Top.computes C u

  ua : ∀ C p X Y → E C p X Y → X ≡ Y
  ua C p X Y = decode (univalent C p X Y)

  compute : ∀ C p X Y e x → subst (V C p) (ua C p X Y e) x ≡ action C p X Y e x
  compute C p X Y e x = trans (transport-at C p X Y (ua C p X Y e) x)
    (cong (λ f → action C p X Y f x) (forth (univalent C p X Y) e))

  module Sections (C : Frame) {k} (I : Set k) (ends : Bool → I) (shrink : ∀ s → ends false ≡ s) =
    Universe.Univalence model C I ends shrink i (E C) (univalent C) (action C) (compute C)
