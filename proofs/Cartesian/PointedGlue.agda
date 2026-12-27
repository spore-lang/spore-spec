{-# OPTIONS --safe --without-K #-}

-- Local Glue in the single pointed universe. Normalize the shared
-- equivalence by equivalence induction. The map on the marks is
-- arbitrary and is NEVER inverted. Keep the local evidence as well.
module Cartesian.PointedGlue where

open import Foundation
open import Cartesian.Pointed
open import Cartesian.PointedEquiv using (Equiv; IsEquiv; path-to-equiv; identity; Fib; module Internal)
open import Cartesian.Higher using (Iso; iso; encode; decode; back; forth; compose)

private
  variable
    i : Level

Univalence : ∀ i → Set (lsuc i)
Univalence i = (X Y : Set i) → IsEquiv (path-to-equiv {X = X} {Y})

-- A whole component of the partial equivalence, including the
-- proof of equivalence. Use the same parameter change on all rows.
module Shared {i} (Z : Set i) where
  Shape = Σ (Set i) λ X → Equiv X Z
  centre : Shape
  centre = Z , identity Z

  module Given (u : Univalence i) where
    path : ∀ (s : Shape) → fst s ≡ Z
    path (X , e) = fst (fst (u X Z e))

    private
      along : ∀ {X} (p : X ≡ Z) → centre ≡ (X , path-to-equiv p)
      along refl = refl

    align : ∀ s → centre ≡ s
    align (X , e) = trans (along (path (X , e))) (cong (X ,_) (snd (fst (u X Z e))))

    -- The first projection remembers exactly the equivalence, in
    -- the direction from the attached type into the base.
    orientation : ∀ s → sym (cong fst (align s)) ≡ path s
    orientation (X , e) = compute (path (X , e)) e (snd (fst (u X Z e)))
      where
        compute : ∀ {Y} (p : Y ≡ Z) d (q : path-to-equiv p ≡ d) →
          sym (cong fst (trans (along p) (cong (Y ,_) q))) ≡ p
        compute refl ._ refl = refl

    straight : align centre ≡ refl
    straight = cancel (align centre) (align centre) (sym (loop (align centre)))
      where
        loop : ∀ {s} (p : centre ≡ s) → trans (align centre) p ≡ align s
        loop refl = right (align centre)
          where
            right : ∀ {s} (p : centre ≡ s) → trans p refl ≡ p
            right refl = refl
        cancel : ∀ {s} (q : centre ≡ s) (p : centre ≡ centre) → q ≡ trans p q → p ≡ refl
        cancel refl p e = trans (right p) (sym e)
          where
            right : ∀ {s} (p : centre ≡ s) → p ≡ trans p refl
            right refl = refl

    unit : path centre ≡ refl
    unit = cong fst (snd (u Z Z (identity Z)) (refl , refl))

module Row (V : Set) {i} {Z : Set i} (K : Z → Pointed i) where
  open Shared Z
  open Internal V using (module Pair)

  B : Type ⊤ i
  B = Z , λ _ → K
  Base = Σ Z λ z → fst (K z)
  Data : Shape → Set (lsuc i)
  Data (X , e) = Σ (X → Pointed i) λ H →
    snd (forget (Pair.E (X , (λ _ → H)) B)) tt e

  Clause = Σ Shape Data
  local : Clause → Set i
  local ((X , e) , H , k) = Σ X λ x → fst (H x)
  forward : ∀ c → local c → Base
  forward ((X , e) , H , k) (x , a) = fst e x , fst k x a

  Normal = Data centre
  plain : Normal
  plain = K , snd (Pair.qualify B B (id , (λ _ _ → id)) (snd (identity Z))) tt

  attach : Normal → Clause
  attach d = centre , d
  values : Normal → Z → Set i
  values d z = fst (fst d z)
  project : ∀ d z → values d z → fst (K z)
  project d = fst (snd d)

  -- Exact input of glue at an active row. The underlying equality
  -- is a boundary equality, stronger than an internal Path.
  Input : Clause → Base → Set i
  Input c = Fib (forward c)

  Relative : Normal → Base → Set i
  Relative d (z , v) = Fib (project d z) v

  private
    -- Use the base attachment to align the shared input first.
    full : ∀ d b → Iso (Relative d b) (Input (attach d) b)
    encode (full d (z , v)) (a , p) = (z , a) , cong (z ,_) p
    decode (full d ._) ((z , a) , refl) = a , refl
    back (full d (z , ._)) (a , refl) = refl
    forth (full d ._) ((z , a) , refl) = refl

    across : ∀ {c c′} → c ≡ c′ → ∀ b → Iso (Input c b) (Input c′ b)
    across refl b = iso id id (λ _ → refl) (λ _ → refl)

  module With (u : Univalence i) where
    open Given u using (align)
    normal : Clause → Normal
    normal (s , a) = subst Data (sym (align s)) a

    returns : ∀ d → normal (attach d) ≡ d
    returns d = cong (λ p → subst Data (sym p) d) (Given.straight u)

    -- The type, map AND proof on the face, not just their codes.
    on-face : ∀ c → attach (normal c) ≡ c
    on-face (s , a) = shift (align s) a
      where
        shift : ∀ {s} (p : centre ≡ s) a → attach (subst Data (sym p) a) ≡ (s , a)
        shift refl a = refl

    local-iso : ∀ c b → Iso (Relative (normal c) b) (Input c b)
    local-iso c b = compose (full (normal c) b) (across (on-face c) b)

    -- A partial system is first glued at each actual probe. When
    -- several clauses hold, coherence is checked on the whole datum.
    pick : ∀ {P : Set} → (P → Clause) → Dec P → Normal
    pick side (yes p) = normal (side p)
    pick side (no _) = plain

    module Face {P : Set} (side : P → Clause) where
      select = pick side

      active : (∀ p q → side p ≡ side q) → ∀ h p → attach (select h) ≡ side p
      active eq (yes q) p = trans (on-face (side q)) (eq q p)
      active eq (no n) p = abort (n p)

      selected : (∀ p q → side p ≡ side q) → ∀ h p → normal (side p) ≡ select h
      selected eq (yes q) p = cong normal (eq p q)
      selected eq (no n) p = abort (n p)

      Part : Dec P → Base → Set i
      Part (yes p) b = Input (side p) b
      Part (no _) b = Unit i

      law : ∀ h b → Iso (Relative (select h) b) (Part h b)
      law (yes p) b = local-iso (side p) b
      law (no _) (z , v) = iso (λ _ → star) (λ _ → v , refl)
        (λ { (.v , refl) → refl }) (λ { star → refl })


      given : ∀ h b → (∀ p → Input (side p) b) → Part h b
      given (yes p) b t = t p
      given (no _) b t = star

      -- beta and eta include the supplied equality f(t) = b.
      insert : ∀ h b → Part h b → Relative (select h) b
      insert h b = decode (law h b)
      inspect : ∀ h b → Relative (select h) b → Part h b
      inspect h b = encode (law h b)
      beta : ∀ h b t → inspect h b (insert h b t) ≡ t
      beta h b = forth (law h b)
      eta : ∀ h b x → insert h b (inspect h b x) ≡ x
      eta h b = back (law h b)

      view : ∀ h b → Part h b → {p : P} → Σ Clause (λ d → Input d b)
      view (yes q) b t = side q , t
      view (no n) b t {p} = abort (n p)

      on-all : ∀ h b (t : ∀ p → Input (side p) b) →
        (∀ p q → _≡_ {A = Σ Clause (λ d → Input d b)} (side p , t p) (side q , t q)) →
        ∀ p → view h b (inspect h b (insert h b (given h b t))) {p} ≡ (side p , t p)
      on-all (yes q) b t a p = trans (cong (side q ,_) (beta (yes q) b (t q))) (a q p)
      on-all (no n) b t a p = abort (n p)

    module Reindex {P Q : Set} (side : P → Clause) (next : Q → Clause)
                   (f : P → Q) (g : Q → P) where
      open Face side using (select; insert; given)
      module Other = Face next using (select; insert; given)
      stable : (∀ p q → side p ≡ next q) → ∀ h k → select h ≡ pick next k
      stable a (yes p) (yes q) = cong normal (a p q)
      stable a (yes p) (no n) = abort (n (f p))
      stable a (no n) (yes q) = abort (n (g q))
      stable a (no _) (no _) = refl

      joint : ∀ b (t : ∀ p → Input (side p) b) (w : ∀ q → Input (next q) b) →
        (∀ p q → _≡_ {A = Σ Clause (λ d → Input d b)} (side p , t p) (next q , w q)) →
        ∀ h k → _≡_ {A = Σ Normal (λ d → Relative d b)}
          (select h , insert h b (given h b t))
          (Other.select k , Other.insert k b (Other.given k b w))
      joint b t w a (yes p) (yes q) =
        cong (λ d → normal (fst d) , decode (local-iso (fst d) b) (snd d)) (a p q)
      joint b t w a (yes p) (no n) = abort (n (f p))
      joint b t w a (no m) (yes q) = abort (m (g q))
      joint b t w a (no _) (no _) = refl
