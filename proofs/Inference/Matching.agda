{-# OPTIONS --safe --without-K #-}

-- Local inversion at injective nominal constructors. An ordinary call,
-- projection or opaque constant may occur as a rigid name, never as a
-- constructor to invert. Numbers are resolved binder positions.
open import Foundation
open import Cartesian.Decision using (Decide; decided; and?; bool?)

module Inference.Matching {Name : Set} (names : Decide Name) where

open import Arithmetic.Natural using (+-zero; +-suc)
open import Evidence.Decision public using (Choice; hit; miss; then-match; Witness; extract; nat?)
open import Evidence.Decision using (Subsingleton)

infixl 7 _∙_ _∗_
data Code : Set where
  ref : Name → Code
  _∙_ : Code → Code → Code

data Pattern : Set where
  rigid : Code → Pattern
  meta prior : ℕ → Pattern
  _∗_ : Pattern → Pattern → Pattern

private
  variable
    X : Set

codes : Decide Code
codes (ref x) (ref y) with names x y
... | yes p = yes (cong ref p)
... | no ne = no (ne ∘ cong (λ { (ref z) → z ; _ → x }))
codes (ref _) (_ ∙ _) = no λ ()
codes (_ ∙ _) (ref _) = no λ ()
codes (a ∙ b) (c ∙ d) with codes a c | codes b d
... | yes p | yes q = yes (cong₂ _∙_ p q)
... | no ne | _ = no (ne ∘ cong (λ { (z ∙ _) → z ; _ → a }))
... | _ | no ne = no (ne ∘ cong (λ { (_ ∙ z) → z ; _ → b }))

choice : Decide X → Decide (Choice X)
choice eq miss miss = yes refl
choice eq miss (hit _) = no λ ()
choice eq (hit _) miss = no λ ()
choice eq (hit x) (hit y) with eq x y
... | yes p = yes (cong hit p)
... | no ne = no (ne ∘ cong (λ { (hit z) → z ; _ → x }))

inj : {x y : X} → hit x ≡ hit y → x ≡ y
inj {x = x} = cong (λ { (hit z) → z ; _ → x })

lookup : ℕ → List X → Choice X
lookup i [] = miss
lookup zero (x ∷ _) = hit x
lookup (suc i) (_ ∷ xs) = lookup i xs

_⊛_ : Choice Code → Choice Code → Choice Code
hit a ⊛ hit b = hit (a ∙ b)
_ ⊛ _ = miss

-- A prior argument is substituted, never solved for. Keep its prefix
-- separate from the implicit substitution, including on a failed lookup.
inst : List Code → List Code → Pattern → Choice Code
inst us xs (rigid x) = hit x
inst us xs (meta i) = lookup i us
inst us xs (prior i) = lookup i xs
inst us xs (a ∗ b) = inst us xs a ⊛ inst us xs b

data Equation : Set where
  match : Pattern → List Code → Code → Equation
  invalid : Equation

Fits : List Code → List Equation → Set
Fits us [] = ⊤
Fits us (invalid ∷ _) = ⊥
Fits us (match p xs t ∷ qs) = (inst us xs p ≡ hit t) × Fits us qs

fits? : ∀ us qs → Dec (Fits us qs)
fits? us [] = yes tt
fits? us (invalid ∷ _) = no id
fits? us (match p xs t ∷ qs) = and? (choice codes (inst us xs p) (hit t)) (fits? us qs)

fits-unique : ∀ us qs → Subsingleton (Fits us qs)
fits-unique us [] _ _ = refl
fits-unique us (invalid ∷ _) ()
fits-unique us (match _ _ _ ∷ qs) (p , s) (q , t) =
  cong₂ _,_ (decided (choice codes) p q) (fits-unique us qs s t)

-- Coverage is a syntactic condition on the *patterns*, independent
-- of the proposed solution, the actual terms and the search algorithm.
private
  _∨_ : Bool → Bool → Bool
  true ∨ _ = true
  false ∨ b = b

  occurs : ℕ → Pattern → Bool
  occurs i (meta j) with nat? i j
  ... | yes _ = true
  ... | no _ = false
  occurs i (a ∗ b) = occurs i a ∨ occurs i b
  occurs _ _ = false

mentioned : ℕ → List Equation → Bool
mentioned i [] = false
mentioned i (invalid ∷ _) = false
mentioned i (match p _ _ ∷ qs) = occurs i p ∨ mentioned i qs

Grounded : ℕ → ℕ → List Equation → Set
Grounded i zero qs = ⊤
Grounded i (suc n) qs = (mentioned i qs ≡ true) × Grounded (suc i) n qs

private
  grounded? : ∀ i n qs → Dec (Grounded i n qs)
  grounded? i zero qs = yes tt
  grounded? i (suc n) qs = and? (bool? (mentioned i qs) true) (grounded? (suc i) n qs)

  same-ground : ∀ i n qs → Subsingleton (Grounded i n qs)
  same-ground i zero qs _ _ = refl
  same-ground i (suc n) qs (h , u) (k , v) =
    cong₂ _,_ (decided bool? h k) (same-ground (suc i) n qs u v)

-- Pick the first observation of a slot. Checking *all* equations below
-- is what detects incompatible later observations or a wrong rigid head.
private
  _or_ : Choice X → Choice X → Choice X
  miss or b = b
  hit a or _ = hit a

  find : ℕ → Pattern → Code → Choice Code
  find i (meta j) t with nat? i j
  ... | yes _ = hit t
  ... | no _ = miss
  find i (a ∗ b) (x ∙ y) = find i a x or find i b y
  find _ _ _ = miss

  Agrees : Choice Code → Bool → Choice Code → Set
  Agrees u b miss = b ≡ false
  Agrees u b (hit x) = (b ≡ true) × (u ≡ hit x)

  first : ∀ {u a b} v w → Agrees u a v → Agrees u b w → Agrees u (a ∨ b) (v or w)
  first miss w refl q = q
  first (hit _) w (refl , p) q = refl , p

  observe : ∀ i us xs p t → inst us xs p ≡ hit t → Agrees (lookup i us) (occurs i p) (find i p t)
  observe i us xs (rigid _) t e = refl
  observe i us xs (prior _) t e = refl
  observe i us xs (meta j) t e with nat? i j
  ... | no _ = refl
  ... | yes refl = refl , e
  observe i us xs (a ∗ b) (ref _) e = impossible (inst us xs a) (inst us xs b) e
    where
      impossible : ∀ u v {x} → u ⊛ v ≡ hit (ref x) → (occurs i a ∨ occurs i b) ≡ false
      impossible miss _ ()
      impossible (hit _) miss ()
      impossible (hit _) (hit _) ()
  observe i us xs (a ∗ b) (x ∙ y) e =
    first {u = lookup i us} {a = occurs i a} {b = occurs i b} (find i a x) (find i b y)
      (observe i us xs a x (fst parts)) (observe i us xs b y (snd parts))
    where
      split : ∀ u v → (u ⊛ v) ≡ hit (x ∙ y) → (u ≡ hit x) × (v ≡ hit y)
      split miss _ ()
      split (hit _) miss ()
      split (hit _) (hit _) p =
        cong (λ { (hit (u ∙ _)) → hit u ; _ → miss }) p ,
        cong (λ { (hit (_ ∙ v)) → hit v ; _ → miss }) p
      parts = split (inst us xs a) (inst us xs b) e

source : ℕ → List Equation → Choice Code
source i [] = miss
source i (invalid ∷ _) = miss
source i (match p xs t ∷ qs) = find i p t or source i qs

private
  determined : ∀ i us qs → Fits us qs → Agrees (lookup i us) (mentioned i qs) (source i qs)
  determined i us [] _ = refl
  determined i us (invalid ∷ _) ()
  determined i us (match p xs t ∷ qs) (e , es) =
    first {u = lookup i us} {a = occurs i p} {b = mentioned i qs} (find i p t) (source i qs)
      (observe i us xs p t e) (determined i us qs es)

  -- The actual candidate is computed before replaying any equations.
  gather : ℕ → ℕ → List Equation → Choice (List Code)
  gather i zero qs = hit []
  gather i (suc n) qs = then-match (source i qs) λ x →
    then-match (gather (suc i) n qs) λ xs → hit (x ∷ xs)

  correct : ∀ i qs us → Fits us qs → (xs : List Code) →
    (∀ j → lookup j xs ≡ lookup (i + j) us) →
    Grounded i (length xs) qs → gather i (length xs) qs ≡ hit xs
  correct i qs us s [] at h = refl
  correct i qs us s (x ∷ xs) at (h , hs)
      with source i qs | determined i us qs s
  ... | miss | p = abort (clash (trans (sym h) p))
    where
      clash : true ≡ false → ⊥
      clash ()
  ... | hit y | _ , e with gather (suc i) (length xs) qs | correct (suc i) qs us s xs
      (λ j → trans (at (suc j)) (cong (λ k → lookup k us) (+-suc i j))) hs
  ...   | miss | ()
  ...   | hit ys | rec = cong₂ (λ a as → hit (a ∷ as)) (inj head) (inj rec)
    where
      head = trans (sym e) (trans (sym (cong (λ k → lookup k us) (+-zero i))) (sym (at zero)))

-- Groundedness is required even when an unrelated classifier would
-- rule out all but one term. The checker never enumerates inhabitants.
module Problem (n : ℕ) (qs : List Equation) where
  candidate = gather 0 n qs
  Valid : List Code → Set
  Valid us = Grounded 0 n qs × (length us ≡ n) × Fits us qs

  recover : ∀ us → Valid us → candidate ≡ hit us
  recover us (w , l , f) = trans (sym eq) (correct 0 qs us f us (λ _ → refl) (subst (λ k → Grounded 0 k qs) (sym l) w))
    where eq = cong (λ k → gather 0 k qs) l

  principal : ∀ {us vs} → Valid us → Valid vs → us ≡ vs
  principal p q = inj (trans (sym (recover _ p)) (recover _ q))

  coherent : ∀ us → Subsingleton (Valid us)
  coherent us (w , l , p) (v , m , q) = cong₂ _,_ (same-ground 0 n qs w v)
    (cong₂ _,_ (decided nat? l m) (fits-unique us qs p q))

  solve : Dec (Σ (List Code) Valid)
  solve = run candidate refl
    where
      run : ∀ c → candidate ≡ c → Dec (Σ (List Code) Valid)
      run miss e = no λ { (us , v) → clash (trans (sym e) (recover us v)) }
        where
          clash : ∀ {us : List Code} → miss ≡ hit us → ⊥
          clash ()
      run (hit us) e with and? (grounded? 0 n qs) (and? (nat? (length us) n) (fits? us qs))
      ... | yes d = yes (us , d)
      ... | no bad = no λ { (vs , v) →
        bad (subst Valid (inj (trans (sym (recover vs v)) e)) v) }
