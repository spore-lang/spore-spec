{-# OPTIONS --safe --without-K #-}

-- Transport on genuine readings, as opposed to transport only
-- on completed cubes. A finite probe can be changed one name at
-- a time. There is no bound on the number of external names.
module Cartesian.ProbeLines where

open import Foundation
open import Cartesian.Faces using (Dim; end; var; _+ᵈ_; bound; free; merge; embed; lift; act-dim; _·_; act-assoc)
open import Cartesian.Decision using (Decide; module Test; decided)
open import Cartesian.ProbeTypes using (Code; module Model)
open import Cartesian.Observed using (module AtProbe)
open import PathRules using (Rules; module Derived)

Member : ∀ {V : Set} → V → List V → Set
Member x [] = ⊥
Member x (y ∷ ys) = (x ≡ y) ⊎ Member x ys

record Finite (V : Set) : Set where
  constructor list
  field
    equal : Decide V
    names : List V
    covers : ∀ x → Member x names
open Finite public

one : Finite ⊤
one = list (λ _ _ → yes refl) (tt ∷ []) (λ _ → inl refl)

more : ∀ {V} → Finite V → Finite (⊤ +ᵈ V)
equal (more k) = Cartesian.Decision.under (equal k)
names (more k) = bound tt ∷ map free (names k)
covers (more k) (bound _) = inl refl
covers (more k) (free x) = inr (weaken (names k) (covers k x))
  where
    weaken : ∀ xs → Member x xs → Member (free {I = ⊤} x) (map free xs)
    weaken [] ()
    weaken (_ ∷ _) (inl refl) = inl refl
    weaken (_ ∷ xs) (inr p) = inr (weaken xs p)

private
  variable
    i : Level
    X V : Set

module Probe (R : Rules) {U} (eq : Decide U) where
  open Derived R using (funext)
  open Model R eq using (Env; unit-at)
  open Test eq using (coord?)

  plug : Dim U → Env (⊤ +ᵈ U)
  plug t = merge (λ _ → t) var

  Travel : Code (Env X) i → Set i
  Travel {X} (Z , H) = ∀ (l : X → Dim (⊤ +ᵈ U)) s t z → H (plug s · l) z → H (plug t · l) z

  -- Factor through another block of names. The old names can be
  -- duplicated, permuted, identified, or sent to endpoints.
  module Pull {X V i} (δ : X → Dim V) (A : Code (Env X) i) (go : Travel A) where
    H : Env V → fst A → Set i
    H ρ z = snd A (ρ · δ) z
    slide : ∀ (l : V → Dim (⊤ +ᵈ U)) s t z → H (plug s · l) z → H (plug t · l) z
    slide l s t z a = subst (λ γ → snd A γ z) (compare t)
      (go (l · δ) s t z (subst (λ γ → snd A γ z) (sym (compare s)) a))
      where
        compare : ∀ d → plug d · l · δ ≡ (plug d · l) · δ
        compare d = funext λ x → act-assoc (plug d) l (δ x)

  module Block {V} (k : Finite V) where
    private
      equal-on : ∀ (a b : Env V) xs → Dec (∀ x → Member x xs → a x ≡ b x)
      equal-on a b [] = yes λ _ ()
      equal-on a b (x ∷ xs) with coord? (a x) (b x) | equal-on a b xs
      ... | no n | _ = no λ h → n (h x (inl refl))
      ... | yes p | no n = no λ h → n (λ y l → h y (inr l))
      ... | yes p | yes h = yes λ { .x (inl refl) → p ; y (inr l) → h y l }

    same? : Decide (Env V)
    same? a b with equal-on a b (names k)
    ... | yes h = yes (funext λ x → h x (covers k x))
    ... | no n = no λ p → n (λ x _ → cong (λ q → q x) p)

    -- Only the selected original name changes. References to
    -- other names in its new value cannot themselves be captured.
    line : Env V → V → V → Dim (⊤ +ᵈ U)
    line a x y with equal k x y
    ... | yes _ = var (bound tt)
    ... | no _ = embed (a y)

    private
      plain : ∀ t d → act-dim (plug t) (embed d) ≡ d
      plain t (end _) = refl
      plain t (var _) = refl

      initial : ∀ a x → plug (a x) · line a x ≡ a
      initial a x = funext go
        where
          go : ∀ y → act-dim (plug (a x)) (line a x y) ≡ a y
          go y with equal k x y
          ... | yes p = cong a p
          ... | no n = plain (a x) (a y)

      target : ∀ (a b : Env V) x → (plug (b x) · line a x) x ≡ b x
      target a b x with equal k x x
      ... | yes _ = refl
      ... | no n = abort (n refl)

      kept : ∀ a b x y → a y ≡ b y → (plug (b x) · line a x) y ≡ b y
      kept a b x y p with equal k x y
      ... | yes q = cong b q
      ... | no n = trans (plain (b x) (a y)) p

    module Given {i} (P : Env V → Set i)
        (move : ∀ l s t → P (plug s · l) → P (plug t · l)) where
      private
        change : ∀ a b → P a → ∀ xs →
          Σ (Env V) λ c → P c × (∀ x → Member x xs → c x ≡ b x)
        change a b p [] = a , p , λ _ ()
        change a b p (x ∷ xs) =
          let (c , q , keep) = change a b p xs
              r = move (line c x) (c x) (b x) (subst P (sym (initial c x)) q)
          in (plug (b x) · line c x) , r ,
             λ { .x (inl refl) → target c b x ; y (inr l) → kept c b x y (keep y l) }

        across : ∀ a → P a → ∀ b → P b
        across a p b =
          let (c , q , h) = change a b p (names k)
          in subst P (funext λ x → h x (covers k x)) q

      extend : ∀ a → P a → ∀ b → P b
      extend a p b with same? a b
      ... | yes e = subst P e p
      ... | no _ = across a p b

      returns : ∀ a p → extend a p a ≡ p
      returns a p with same? a a
      ... | yes e = cong (λ q → subst P q p) (decided same? e refl)
      ... | no n = abort (n refl)

  module Complete {X V i} (k : Finite V) (δ : X → Dim V) (A : Code (Env X) i)
      (go : Travel A) (z : fst A) =
    Block.Given k (λ ρ → snd A (ρ · δ) z) (λ l s t → Pull.slide δ A go l s t z)
      using (extend; returns)

  covered : (k : Finite U) (A : Code (Env X) i) → Travel A → AtProbe.Covered R eq A
  covered k A go α x y =
    let F = λ γ → snd A γ x
        p = unit-at α
        z = subst F (sym p) y
    in Complete.extend k α A go x var z ,
       trans (cong (subst F p) (Complete.returns k α A go x var z)) (cancel F p y)
    where
      cancel : ∀ {i} {X : Set} (P : X → Set i) {a b} (q : a ≡ b) u →
        subst P q (subst P (sym q) u) ≡ u
      cancel P refl u = refl
