{-# OPTIONS --safe --without-K #-}

-- A finite family of symbolic inputs for a dependent goal. Leaves
-- are fresh slots, not samples. In particular the last exposed list
-- tail can stand for *any* remaining spine, including one containing
-- functions. A blocked symbolic computation never proves the goal.
open import Inference.Program.Syntax
open import Foundation

module Inference.Program.Partition {Name : Set} (D : Language.Program Name) (ks : List ℤ) where

open Language Name
open import Inference.Program.Patterns using (free)
open import Inference.Program.Rank D hiding (join; push)
open import Inference.Program.Match Name using (module Change; restrict)
import Evidence.Matrix as M
open import Evidence.Decision using (nat?)

Assignment = ℕ → Value

private
  -- Disjoint names in a product. Reusing a single neutral for two
  -- independent fields would validate the false proof fst = snd.
  even odd : ℕ → ℕ
  even zero = zero
  even (suc i) = suc (suc (even i))
  odd i = suc (even i)

  merge : Assignment → Assignment → Assignment
  merge σ τ zero = σ zero
  merge σ τ (suc zero) = τ zero
  merge σ τ (suc (suc i)) = merge (λ k → σ (suc k)) (λ k → τ (suc k)) i

  first : ∀ σ τ i → merge σ τ (even i) ≡ σ i
  first σ τ zero = refl
  first σ τ (suc i) = first (σ ∘ suc) (τ ∘ suc) i

  second : ∀ σ τ i → merge σ τ (odd i) ≡ τ i
  second σ τ zero = refl
  second σ τ (suc i) = second (σ ∘ suc) (τ ∘ suc) i

  module Rename (f : ℕ → ℕ) (τ σ : Assignment) (p : ∀ i → τ (f i) ≡ σ i) where
    module R = Change (neutral ∘ f)
    module T = Change τ
    module S = Change σ

    mutual
      value : ∀ x → T.val (R.val x) ≡ S.val x
      value (neutral i) = p i
      value (other xs i) = cong (restrict xs) (p i)
      value (lit _) = refl
      value (flag _) = refl
      value one = refl
      value none = refl
      value (pack k x y) = cong₂ (pack k) (value x) (value y)
      value (wrap k x) = cong (wrap k) (value x)
      value (global _) = refl
      value (closure b ρ) = cong (closure b) (environment ρ)

      environment : ∀ ρ → T.env (R.env ρ) ≡ S.env ρ
      environment [] = refl
      environment (x ∷ ρ) = cong₂ _∷_ (value x) (environment ρ)

  module L = Change (neutral ∘ even)
  module R = Change (neutral ∘ odd)

  split : Pair → Value × Value → Value
  split k (x , y) = pack k (L.val x) (R.val y)

  push : Value × Env → Env
  push (x , xs) = L.val x ∷ R.env xs

  hole : Env
  hole = neutral 0 ∷ []

-- Verification and counterexample search use the same decomposition.
-- A symbolic leaf can stand for arbitrary data. A concrete leaf can
-- only refute the goal, and only after its type has been rechecked.
private
  module Generate (fallback : Ty → Env) (numbers : Env) where
    cells : ℕ → Ty → Env
    cells zero a = fallback a
    cells (suc d) (list a) = none ∷ map (split item) (M.cross (cells d a) (cells d (list a)))
    -- A product also represents a telescope of independent fields.
    -- Its right association must not hide later columns from search.
    cells (suc d) (product a b) = map (split tuple) (M.cross (cells (suc d) a) (cells (suc d) b))
    cells (suc d) (sum a b) = map (wrap left) (cells d a) ++ map (wrap right) (cells d b)
    cells (suc d) (tree a i) = map (wrap left) (cells d a) ++ map (wrap right) (fallback (i ⇒ tree a i))
    cells (suc d) int = numbers
    cells (suc d) bool = flag false ∷ flag true ∷ []
    cells (suc d) a = fallback a

    inputs : ℕ → List Ty → List Env
    inputs d [] = [] ∷ []
    inputs d (a ∷ as) = map push (M.cross (cells d a) (inputs d as))

  -- Include two distinguishable values outside the tests so that
  -- two unrelated fields need not agree just because neither matched.
  digits : Env
  digits = map lit (pos (suc (M.bound ks)) ∷ M.samples M.number ks)

  leaves : Ty → Env
  leaves int = digits
  leaves bool = flag false ∷ flag true ∷ []
  leaves unit = one ∷ []
  leaves (list _) = none ∷ []
  leaves _ = []

open Generate (λ _ → hole) (other ks 0 ∷ map lit ks) public
open Generate leaves digits public using () renaming (inputs to candidates)

-- Propose a concrete valuation of the slots appearing in one refined
-- caller. Use the same representatives as counterexample search. In
-- particular the first integer is outside the program's literal tests.
-- This is just a proposal: recheck the entire instantiated telescope.
private
  fill : ℕ → Ty → ℕ → Assignment → Assignment
  fill d a i σ j with nat? i j
  ... | no _ = σ j
  ... | yes _ with Generate.cells leaves digits d a
  ...   | x ∷ _ = x
  ...   | [] = σ j

  assign : ℕ → Ty → Value → Assignment → Assignment
  assign d a (neutral i) = fill d a i
  assign d int (other _ i) = fill d int i
  assign d (product a b) (pack tuple x y) = assign d a x ∘ assign d b y
  assign d (list a) (pack item x y) = assign d a x ∘ assign d (list a) y
  assign d (sum a _) (wrap left x) = assign d a x
  assign d (sum _ b) (wrap right x) = assign d b x
  assign _ _ _ = id

propose : ℕ → List Ty → Env → Assignment
propose d (a ∷ as) (v ∷ vs) = assign d a v (propose d as vs)
propose _ _ _ = neutral

private
  variable
    v w x y : Value
    xs ys : Env

  Instance : Value → Env → Set
  Instance x xs = Σ Value λ v → At v xs × (Σ Assignment λ σ → Change.val σ v ≡ x)

  any : ∀ v → Instance v hole
  any v = _ , here , (λ _ → v) , refl

  join : ∀ k → Instance x xs → Instance y ys →
    Instance (pack k x y) (map (split k) (M.cross xs ys))
  join k (u , h , σ , refl) (v , j , τ , refl) =
    _ , M.mapped (split k) (M.paired h j) , merge σ τ ,
    cong₂ (pack k) (Rename.value even _ _ (first σ τ) u) (Rename.value odd _ _ (second σ τ) v)

covers : ∀ d a {x y} → Related a x y → Instance x (cells d a)
covers zero _ _ = any _
covers (suc d) (list a) empty′ = none , here , neutral , refl
covers (suc d) (list a) (cell′ h t) with join item (covers d a h) (covers d (list a) t)
... | x , p , q = x , there p , q
covers (suc d) (product a b) (pair′ l r) = join tuple (covers (suc d) a l) (covers (suc d) b r)
covers (suc d) (sum a b) (first′ l) with covers d a l
... | x , h , σ , refl = _ , M.prefix (M.mapped (wrap left) h) , σ , refl
covers (suc d) (sum a b) (second′ r) with covers d b r
... | x , h , σ , refl = _ , M.suffix (map (wrap left) (cells d a)) (M.mapped (wrap right) h) , σ , refl
covers (suc d) bool (scalar false) = _ , here , neutral , refl
covers (suc d) bool (scalar true) = _ , there here , neutral , refl
covers (suc d) int (scalar i) with M.present i ks in p
... | yes h = lit i , there (M.mapped lit h) , neutral , refl
... | no _ = other ks 0 , here , (λ _ → lit i) , outside
  where
  outside : restrict ks (lit i) ≡ lit i
  outside rewrite p = refl
covers (suc d) unit _ = any _
covers (suc d) (tree a i) (tip l) with covers d a l
... | x , h , σ , refl = _ , M.prefix (M.mapped (wrap left) h) , σ , refl
covers (suc d) (tree a i) (split′ {x = x} _) =
  _ , M.suffix (map (wrap left) (cells d a)) here , (λ _ → x) , refl
covers (suc d) (_ ⇒ _) _ = any _

cover : ∀ d as {ρ ξ} → Envs base (map (λ a → a , free) as) ρ ξ →
  Σ Env λ sample → At sample (inputs d as) × (Σ Assignment λ σ → Change.env σ sample ≡ ρ)
cover d [] nil′ = [] , here , neutral , refl
cover d (a ∷ as) (extend r _ e) with covers d a r | cover d as e
... | x , h , σ , refl | xs , j , τ , refl =
  _ , M.mapped push (M.paired h j) , merge σ τ ,
  cong₂ _∷_ (Rename.value even _ _ (first σ τ) x) (Rename.environment odd _ _ (second σ τ) xs)
