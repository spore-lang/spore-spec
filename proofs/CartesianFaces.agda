{-# OPTIONS --safe --without-K #-}

module CartesianFaces where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤; tt)

-- Formal coordinates I are distinct from the coordinates X that remain.
data _⊎_ (I X : Set) : Set where
  bound : I → I ⊎ X
  free  : X → I ⊎ X

data Dim (X : Set) : Set where
  end : Bool → Dim X
  var : X → Dim X

-- Raw endpoint formulas. No diagonal, meet or reversal on Dim.
data Face (X : Set) : Set where
  const : Bool → Face X
  at : X → Bool → Face X
  meet join : Face X → Face X → Face X

test : ∀ {X} → Dim X → Bool → Face X
test (var x) b = at x b
test (end false) false = const true
test (end false) true  = const false
test (end true)  false = const false
test (end true)  true  = const true

act : ∀ {X Y} → (X → Dim Y) → Face X → Face Y
act σ (const b) = const b
act σ (at x b) = test (σ x) b
act σ (meet p q) = meet (act σ p) (act σ q)
act σ (join p q) = join (act σ p) (act σ q)

-- S-dimension-apply projects away the formal prefix before specialization.
project : ∀ {I X} → Face (I ⊎ X) → Face X
project (const b) = const b
project (at (bound i) b) = const false
project (at (free x) b)  = at x b
project (meet p q) = meet (project p) (project q)
project (join p q) = join (project p) (project q)

embed : ∀ {I Y} → Dim Y → Dim (I ⊎ Y)
embed (var y) = var (free y)
embed (end b) = end b

lift : ∀ {I X Y} → (X → Dim Y) → I ⊎ X → Dim (I ⊎ Y)
lift σ (bound i) = var (bound i)
lift σ (free x)  = embed (σ x)

project-test : ∀ {I Y} (d : Dim Y) b →
  project {I} (test (embed d) b) ≡ test d b
project-test (var y) b = refl
project-test (end false) false = refl
project-test (end false) true  = refl
project-test (end true)  false = refl
project-test (end true)  true  = refl

-- Free coordinates can be renamed, identified, or replaced by endpoints.
-- Substitution is lifted over the bound block without capturing its names.
project-substitution : ∀ {I X Y} (σ : X → Dim Y) (φ : Face (I ⊎ X)) →
  project (act (lift σ) φ) ≡ act σ (project φ)
project-substitution σ (const b) = refl
project-substitution σ (at (bound i) b) = refl
project-substitution σ (at (free x) b) = project-test (σ x) b
project-substitution σ (meet p q)
  rewrite project-substitution σ p | project-substitution σ q = refl
project-substitution σ (join p q)
  rewrite project-substitution σ p | project-substitution σ q = refl

-- A closed-face observer suffices to refute the endpoint-intersection shortcut.
data NoVar : Set where

closed : Face NoVar → Bool
closed (const b) = b
closed (at () b)
closed (meet p q) with closed p
... | false = false
... | true = closed q
closed (join p q) with closed p
... | true = true
... | false = closed q

both-ends : Face (⊤ ⊎ NoVar)
both-ends = join (at (bound tt) false) (at (bound tt) true)

specialize : Bool → ⊤ ⊎ NoVar → Dim NoVar
specialize b (bound tt) = end b
specialize b (free ())

projected-is-empty : closed (project both-ends) ≡ false
projected-is-empty = refl

shortcut-is-full : closed (meet (act (specialize false) both-ends)
                                (act (specialize true) both-ends)) ≡ true
shortcut-is-full = refl
