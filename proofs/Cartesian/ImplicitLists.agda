{-# OPTIONS --safe --without-K --two-level #-}

-- Result-directed elaboration for [] and empty[A: Type]() -> List[A] { [] }.
-- Names and type labels belong to the parsed syntax, not to its interpretation.
module Cartesian.ImplicitLists where

open import Foundation
open import Agda.Primitive using (SSet)
open import Cartesian.Decision using (Decide; bool?; and?; choice?)
import Cartesian.FibreCheck as Fibre
open import Cartesian.BoundaryTerms using (Heads)
import Inference.Call as Call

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
      X : Set
  open Fibre (choice? da da) dp endpoint public using (symbols; Normal; atom; neutral; sub; project; comp; resp; Expected)
    renaming (module Local to Rule)

  heads : Heads symbols tt
  Heads.Dependent heads = ⊥
  Heads.Fixed heads = A
  Heads.index heads = list
  Heads.input heads _ = tt
  Heads.dep? heads ()
  Heads.fixed? heads = da

  -- The list notation has its own introduction rule. Both spellings
  -- of the call go through the ordinary telescope checker. In particular
  -- the result constraint and a supplied argument can conflict.
  module Empty where
    open Call (choice? da bool?) hiding (lookup)
    type = ref (inr false)
    head = ref (inr true)
    label = ref ∘ inl
    infer : Code → Choice Code
    infer (ref (inl _)) = hit type
    infer _ = miss

    definition = fn (rigid type ∷ []) [] (rigid head ∗ meta 0)
    implicit-call = args [] []
    written-call = λ b → args (hit (label b) ∷ []) []
    module AtType (call : Arguments) (a : A) =
      In.Apply infer definition call (hit (head ∙ label a))

    -- The index the projection uses is exactly the recovered input.
    recovered : ∀ call a (d : AtType.Derivation call a) → fst d ≡ label a ∷ []
    recovered call a (us , d) = read us (fst (snd (fst d))) (In.checked-result infer definition call _ d)
      where
        read : ∀ vs → length vs ≡ 1 →
          inst vs [] (result definition) ≡ hit (head ∙ label a) → vs ≡ label a ∷ []
        read (x ∷ []) _ p = cong (λ t → t ∷ [])
          (cong (λ { (_ ∙ y) → y ; v → v }) (inj p))
        read (_ ∷ _ ∷ _) () _

  open Empty using (implicit-call; written-call; module AtType)

  Allows : Rhs Name A → A → Set
  Allows brackets a = ⊤
  Allows (omitted f) a = Resolved (lookup f) × AtType.Derivation implicit-call a
  Allows (explicit f b) a = Resolved (lookup f) × AtType.Derivation (written-call b) a

  private
    resolved : ∀ b (p q : Resolved b) → p ≡ q
    resolved empty-list _ _ = refl
    resolved effectful ()
    resolved missing ()

    allowed : ∀ e a (h k : Allows e a) → h ≡ k
    allowed brackets _ _ _ = refl
    allowed (omitted f) a (u , p) (v , q) =
      cong₂ _,_ (resolved (lookup f) u v) (AtType.coherent implicit-call a p q)
    allowed (explicit f b) a (u , p) (v , q) =
      cong₂ _,_ (resolved (lookup f) u v) (AtType.coherent (written-call b) a p q)

    pure? : (b : Binding) → Dec (Resolved b)
    pure? empty-list = yes tt
    pure? effectful = no λ ()
    pure? missing = no λ ()

    allows? : ∀ e a → Dec (Allows e a)
    allows? brackets a = yes tt
    allows? (omitted f) a = and? (pure? (lookup f)) (AtType.check implicit-call a)
    allows? (explicit f b) a = and? (pure? (lookup f)) (AtType.check (written-call b) a)

    recognize : (t : A ⊎ A) → Dec (Σ A λ a → list a ≡ t)
    recognize (other _) = no λ { (_ , ()) }
    recognize (list a) = yes (a , refl)

  module Use (e : Rhs Name A) = Rule list inr-injective recognize (Allows e) (allowed e) (allows? e)
  open Use public using (Checks; check)
  open Use brackets public using (inject)

  -- With no live clause, synth still sees the original expected
  -- type as a hint but does not require an explicit result to match.
  Scoped : Rhs Name A → {X : Set} → Expected X → Set
  Scoped (explicit f a) _ = Resolved (lookup f)
  Scoped brackets n = Checks brackets n
  Scoped (omitted f) n = Checks (omitted f) n

  synth : ∀ e {X} (n : Expected X) → Dec (Scoped e n)
  synth (explicit f a) n = pure? (lookup f)
  synth brackets n = check brackets n
  synth (omitted f) n = check (omitted f) n

  -- Even a dead guard has to produce a pure term for the original
  -- source interface. An explicit argument needs no contextual hint.
  argument : ∀ (e : Rhs Name A) {n : Expected X} → Scoped e n → A
  argument brackets d = fst d
  argument (omitted _) d = fst d
  argument (explicit _ a) _ = a

  module Run (e : Rhs Name A) = Use.Cases e (Scoped e) (synth e)
