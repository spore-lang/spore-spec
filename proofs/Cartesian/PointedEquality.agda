{-# OPTIONS --safe --without-K #-}

-- Two different witnesses for equality. Induction on Id computes
-- strictly on its constructor. A Path remembers a reading at every
-- interior probe, and its induction rule computes up to another Path.
module Cartesian.PointedEquality where

open import Foundation
open import Cartesian.Pointed hiding (module Change)
open import Cartesian.Faces using (Dim; end; var)
open import Cartesian.Coherence using (module Functions)
open import Cartesian.Higher using (Iso; iso; encode; decode; back; forth)
open import PathRules using (Rules; module Derived)

private
  variable
    i j : Level
    J V : Set

-- A default reading carries no evidence of local equality.
-- The reflexivity constructor, by contrast, identifies the two
-- local endpoints together with the projected equality.
data Mark {i} {X : Set i} (H : X → Set i) (x : X) (a : H x) :
          (y : X) → H y → x ≡ y → Set i where
  keep : Mark H x a x a refl
  other : ∀ {y b p} → Mark H x a y b p

lift : (A : Type J i) → fst A → El A
lift A x = x , λ α → point A α x

module Based {J i} (A : Type J i) (a : El A) where
  x = fst a
  H = snd (forget A)

  identity : Family A i
  identity = (x ≡_) , λ α y v p → reset (Mark (H α) x (snd a α) y v p) other

  Id : El A → Type J i
  Id = specialize A identity
  same : El (Id a)
  same = refl , λ _ → keep

  -- Any motive, including one depending on the proof itself.
  module Induction {j} (C : Family (sum A identity) j)
                   (d : El (specialize (sum A identity) C ((x , refl) , λ α → snd a α , keep))) where
    private
      main : ∀ {y} (p : x ≡ y) → fst C (y , p)
      main refl = fst d
      local : ∀ α y v p (m : Mark (H α) x (snd a α) y v p) →
        fst (snd C α (y , p) (v , m) (main p))
      local α .x .(snd a α) .refl keep = snd d α
      local α y v p other = basepoint (snd C α (y , p) (v , other) (main p))

    result : (b : El A) → El (Id b) → Type J j
    result (y , v) (p , m) = specialize (sum A identity) C ((y , p) , λ α → v α , m α)
    induct : ∀ b → (p : El (Id b)) → El (result b p)
    induct (y , v) (p , m) = main p , λ α → local α y (v α) p (m α)
    beta : induct a same ≡ d
    beta = refl

  module Lines (V : Set) where
    paths : Family A i
    paths = (x ≡_) , λ α _ _ _ → reset (V → H α x) (λ _ → point A α x)

    Path : El A → Type J i
    Path = specialize A paths
    constant : El (Path a)
    constant = refl , λ α _ → snd a α

    witness : ∀ b → x ≡ fst b → El (Path b)
    witness b p = lift (Path b) p

    -- The common projection suffices to construct a Path. It is
    -- not enough to decide equality of two paths in the metatheory.
    value : (b : El A) → El (Path b) → Dim V → El A
    value b q (end false) = a
    value b q (end true) = b
    value b q (var v) = x , λ α → snd q α v

    module Weak {j} (C : Family (sum A paths) j)
        (d : El (specialize (sum A paths) C ((x , refl) , λ α → snd a α , snd constant α))) where
      private
        main : ∀ {y} (p : x ≡ y) → fst C (y , p)
        main refl = fst d
      result : (b : El A) → El (Path b) → Type J j
      result (y , v) (p , m) = specialize (sum A paths) C ((y , p) , λ α → v α , m α)
      induct : ∀ b → (p : El (Path b)) → El (result b p)
      induct b q = lift (result b q) (main (fst q))

    module Bridge where
      id-to-path : ∀ b → El (Id b) → El (Path b)
      id-to-path = Induction.induct ((λ z → x ≡ fst z) ,
        λ α _ _ _ → reset (V → H α x) (λ _ → point A α x)) constant

      path-to-id : ∀ b → El (Path b) → El (Id b)
      path-to-id = Weak.induct ((λ z → x ≡ fst z) ,
        λ α z h _p → reset (Mark (H α) x (snd a α) (fst z) (fst h) _p) other) same

      strict : id-to-path a same ≡ constant
      strict = refl

module Lines (V : Set) where
  Path : (A : Type J i) → El A → El A → Type J i
  Path A a = Based.Lines.Path A a V

  witness : (A : Type J i) (a b : El A) → fst a ≡ fst b → El (Path A a b)
  witness A a = Based.Lines.witness A a V

  module Given {J i} (A : Type J i) (a : El A) where
    open Based A a using (Id; same)
    open Based.Lines A a V using (paths; constant; module Weak; module Bridge)
    open Bridge

    module Motive {j} (C : Family (sum A paths) j)
        (d : El (specialize (sum A paths) C ((fst a , refl) , λ α → snd a α , snd constant α))) where
      open Weak C d public using (result; induct)
      beta : El (Path (result a constant) (induct a constant) d)
      beta = witness (result a constant) (induct a constant) d refl

    private
      project : ∀ b p → fst (id-to-path b p) ≡ fst p
      project (._ , _) (refl , _) = refl
      project′ : ∀ b q → fst (path-to-id b q) ≡ fst q
      project′ (._ , _) (refl , _) = refl

    round-id : ∀ b p → El (Path (Id b) (path-to-id b (id-to-path b p)) p)
    round-id b p = witness (Id b) (path-to-id b (id-to-path b p)) p (trans (project′ b (id-to-path b p)) (project b p))
    round-path : ∀ b q → El (Path (Path A a b) (id-to-path b (path-to-id b q)) q)
    round-path b q = witness (Path A a b) (id-to-path b (path-to-id b q)) q (trans (project b (path-to-id b q)) (project′ b q))

  -- The interior of a function path is a function at each
  -- interior coordinate. Its local beta/eta equations just
  -- exchange the order of these arguments.
  module Function (R : Rules) {J i j} (A : Type J i) (D : Family A j)
                  (f g : El (product A D)) where
    open Functions.Paths R (fst f) using (realize; unique) renaming (point to at-x)
    open Derived R using (funext)
    at-input : Family A j
    at-input = (λ x → fst f x ≡ fst g x) , λ α x y _ →
      reset (V → fst (snd D α x y (fst f x))) (λ _ → basepoint (snd D α x y (fst f x)))

    acts : ∀ a → specialize A at-input a ≡ Path (specialize A D a)
      (fst f (fst a) , (λ α → snd f α (fst a) (snd a α)))
      (fst g (fst a) , (λ α → snd g α (fst a) (snd a α)))
    acts a = refl

    pointwise : Iso (El (Path (product A D) f g)) (El (product A at-input))
    encode pointwise (p , h) = at-x p , λ α x y v → h α v x y
    decode pointwise (q , k) = fst (realize q) , λ α v x y → k α x y v
    back pointwise (p , h) = cong (_, h) (unique _ p (snd (realize (at-x p))))
    forth pointwise (q , k) = cong (_, k) (funext (snd (realize q)))

  module Change {J X i} (σ : X → J) (A : Type J i) (a b : El A) where
    a′ : El (pull σ A)
    a′ = fst a , λ ρ → snd a (σ ρ)
    b′ : El (pull σ A)
    b′ = fst b , λ ρ → snd b (σ ρ)
    id-code : pull σ (Based.Id A a b) ≡ Based.Id (pull σ A) a′ b′
    id-code = refl
    path-code : pull σ (Path A a b) ≡ Path (pull σ A) a′ b′
    path-code = refl
