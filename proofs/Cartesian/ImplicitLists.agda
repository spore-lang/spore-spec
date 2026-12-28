{-# OPTIONS --safe --without-K --two-level #-}

-- Result-directed elaboration for [] and empty[A: Type]() -> List[A] { [] }.
-- Names and type labels belong to the parsed syntax, not to its interpretation.
module Cartesian.ImplicitLists where

open import Foundation
open import Agda.Primitive using (SSet)
open import Cartesian.Decision using (Decide; decided; and?; choice?)
open import Cartesian.SideTerms using (Symbols; module Syntax)
open import Cartesian.BoundaryTerms using (Heads)
open import Cartesian.Faces using (Dim)

data Binding : Set where
  empty-list effectful missing : Binding

Resolved : Binding → Set
Resolved empty-list = ⊤
Resolved effectful = ⊥
Resolved missing = ⊥

data Rhs (Name A : Set) : SSet where
  brackets : Rhs Name A
  omitted : Name → Rhs Name A
  explicit : Name → A → Rhs Name A

-- The existing Bodies datatype is strict. It cannot be built by
-- eliminating a fibrant list directly. Agda reconstructs its spine
-- from the reduced cover. A spine contains no terms or derivations.
data Spine {X : Set} : List X → SSet where
  instance
    stop : Spine []
    step : ∀ {x xs} → ⦃ _ : Spine xs ⦄ → Spine (x ∷ xs)

-- An endpoint can also be a non-list type. A neutral p@i does not
-- reveal a list constructor even when both endpoints do.
pattern other a = inl a
pattern list a = inr a

module For {Name A P : Set} (lookup : Name → Binding) (da : Decide A)
    (dp : Decide P) (endpoint : P → Bool → A ⊎ A) where
  private
    variable
      X Y : Set

  -- The argument retained in a residual call is the element type
  -- code. Each specialization returns a list at the matching vertex.
  symbols : Symbols
  Symbols.Sort symbols = ⊤
  Symbols.Vertex symbols _ = A ⊎ A
  Symbols.Edge symbols _ = P
  Symbols.Op symbols _ = ⊥
  Symbols.ends symbols = endpoint
  Symbols.dom symbols ()
  Symbols.arg symbols ()
  Symbols.vertex? symbols = choice? da da
  Symbols.edge? symbols = dp
  Symbols.op? symbols ()

  heads : Heads symbols tt
  Heads.Dependent heads = ⊥
  Heads.Fixed heads = A
  Heads.index heads = list
  Heads.input heads _ = tt
  Heads.dep? heads ()
  Heads.fixed? heads = da

  open Syntax symbols public using (Normal; atom; neutral; sub; project; comp; resp)
  Expected : Set → Set
  Expected X = Normal X tt

  -- This judgment records resolution of the declaration and checks
  -- an explicit argument. No source term carries a typing witness.
  Allows : Rhs Name A → A → Set
  Allows brackets a = ⊤
  Allows (omitted f) a = Resolved (lookup f)
  Allows (explicit f b) a = Resolved (lookup f) × (b ≡ a)

  private
    resolved : ∀ b (p q : Resolved b) → p ≡ q
    resolved empty-list _ _ = refl
    resolved effectful ()
    resolved missing ()

    allowed : ∀ e a (h k : Allows e a) → h ≡ k
    allowed brackets _ _ _ = refl
    allowed (omitted f) _ h k = resolved (lookup f) h k
    allowed (explicit f _) _ (u , p) (v , q) = cong₂ _,_ (resolved (lookup f) u v) (decided da p q)

    pure? : (b : Binding) → Dec (Resolved b)
    pure? empty-list = yes tt
    pure? effectful = no λ ()
    pure? missing = no λ ()

    allows? : ∀ e a → Dec (Allows e a)
    allows? brackets a = yes tt
    allows? (omitted f) a = pure? (lookup f)
    allows? (explicit f b) a = and? (pure? (lookup f)) (da b a)

  Checks : Rhs Name A → Expected X → Set
  Checks e n = Σ A λ a → Allows e a × (atom (list a) ≡ n)

  -- Decode an index equality at List[a]. Only the element labels
  -- need decidable equality, even when X has higher paths.
  private
    Match : A → Expected X → Set
    Match a (atom (list b)) = a ≡ b
    Match a (atom (other _)) = ⊥
    Match a (neutral _ _) = ⊥

    encode : ∀ {a} {n : Expected X} → atom (list a) ≡ n → Match a n
    encode refl = refl

    decode : ∀ {a} (n : Expected X) → Match a n → atom (list a) ≡ n
    decode (atom (list b)) p = cong (λ a → atom (list a)) p
    decode (atom (other _)) ()
    decode (neutral _ _) ()

    back : ∀ {a} {n : Expected X} (p : atom (list a) ≡ n) → decode {a = a} n (encode p) ≡ p
    back refl = refl

    paths : ∀ {a} {n : Expected X} (p q : atom (list a) ≡ n) → p ≡ q
    paths {a = a} refl q = trans (cong (decode {a = a} (atom (list a)))
      (decided da refl (encode q))) (back q)

  inject : ∀ {a b : A} → atom {X} {tt} (list a) ≡ atom (list b) → a ≡ b
  inject p = encode p

  private
    pair : ∀ {B : A → Set} (d d′ : Σ A B) → fst d ≡ fst d′ →
      (∀ a (p q : B a) → p ≡ q) → d ≡ d′
    pair (a , p) (.a , q) refl un = cong (a ,_) (un a p q)

  coherent : ∀ e {n : Expected X} (d d′ : Checks e n) → d ≡ d′
  coherent e d d′ = pair d d′ (inject (trans (snd (snd d)) (sym (snd (snd d′)))))
    λ a → λ { (h , p) (k , q) → cong₂ _,_ (allowed e a h k) (paths p q) }

  check : (e : Rhs Name A) (n : Expected X) → Dec (Checks e n)
  check e (atom (other _)) = no λ { (_ , _ , ()) }
  check e (neutral _ _) = no λ { (_ , _ , ()) }
  check e (atom (list a)) with allows? e a
  ... | yes h = yes (a , h , refl)
  ... | no bad = no λ { (_ , h , p) → bad (subst (Allows e) (inject p) h) }

  -- With no live clause, synth still sees the original expected
  -- type as a hint but does not require an explicit result to match.
  Scoped : Rhs Name A → Expected X → Set
  Scoped (explicit f a) _ = Resolved (lookup f)
  Scoped brackets n = Checks brackets n
  Scoped (omitted f) n = Checks (omitted f) n

  synth : ∀ e (n : Expected X) → Dec (Scoped e n)
  synth (explicit f a) n = pure? (lookup f)
  synth brackets n = check brackets n
  synth (omitted f) n = check (omitted f) n

  -- Even a dead guard has to produce a pure term for the original
  -- source interface. An explicit argument needs no contextual hint.
  argument : ∀ (e : Rhs Name A) {n : Expected X} → Scoped e n → A
  argument brackets d = fst d
  argument (omitted _) d = fst d
  argument (explicit _ a) _ = a

  -- The actual checker returns the entire derivation, including
  -- when the latter was obtained by specialization.
  computes : ∀ e (n : Expected X) (d : Checks e n) → check e n ≡ yes d
  computes e n d with check e n
  ... | yes d′ = cong yes (coherent e d′ d)
  ... | no bad = abort (bad d)

  restrict : ∀ e {n : Expected X} (σ : X → Dim Y) → Checks e n → Checks e (sub σ n)
  restrict e σ (a , h , p) = a , h , cong (sub σ) p

  convert : ∀ e {n m : Expected X} → n ≡ m → Checks e n → Checks e m
  convert e p (a , h , q) = a , h , trans q p
