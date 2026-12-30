{-# OPTIONS --safe --without-K #-}

-- Project the size-change graph to one structural input per definition.
-- A call must be in the *direct* graph and justify the corresponding
-- inequality. The (possibly larger) composition table is checked separately.
module Inference.Program.Flow where

open import Foundation
open import Inference.Program.Syntax
open import Inference.Program.Patterns using (proper)
open import Data.WellFounded using (WF; Acc; below)
open import Data.Dickson using (Fin; first; more)
import Data.Matrix as M
import Data.Decision as C
import Data.CheckClosure as CC
import Data.SizeChange as SCT

private
  variable
    m : ℕ
    g : Grade

-- A forwarded variable keeps its identity. An actual projection has
-- a strict descent witness. The order need not have natural heights.
Transitive : ∀ {X : Set} → (X → X → Set) → Set
Transitive R = ∀ {x y z} → R y x → R z y → R z x

module Measure {X : Set} (R : X → X → Set) (join : Transitive R) where
  Holds : Grade → X → X → Set
  Holds unknown x y = ⊤
  Holds weak x y = x ≡ y
  Holds strong x y = R y x

  subterm : ∀ {g x y z} → Holds g x y → R z y → Holds (proper g) x z
  subterm {unknown} _ _ = tt
  subterm {weak} refl p = p
  subterm {strong} h p = join h p

  chain : ∀ a b {x y z} → Holds a x y → Holds b y z → Holds (M.through a b) x z
  chain unknown _ _ _ = tt
  chain weak _ refl q = q
  chain strong unknown _ _ = tt
  chain strong weak p refl = p
  chain strong strong p q = join p q

Table : ℕ → Set
Table m = CC.Table m 1

cell : Grade → M.Matrix 1
cell g = M.cons (M.cons g M.nil) M.nil

private
  names : ∀ m → List (Fin m)
  names zero = []
  names (suc m) = first ∷ map more (names m)

  listed : ∀ {m} (f : Fin m) → At f (names m)
  listed first = here
  listed (more f) = there (lift (listed f))
    where
    lift : ∀ {m} {i : Fin m} {is} → At i is → At (more i) (map more is)
    lift here = here
    lift (there p) = there (lift p)

  product-cell : ∀ a b → (cell a M.∙ cell b) ≡ cell (M.through a b)
  product-cell a b = cong cell (unit′ (M.through a b))
    where
    unit′ : ∀ g → M.best g unknown ≡ g
    unit′ unknown = refl
    unit′ weak = refl
    unit′ strong = refl

  loop : ∀ g → (cell g M.∙ cell g) ≡ cell g
  loop unknown = refl
  loop weak = refl
  loop strong = refl

  strict : SCT.Strict (cell g) → g ≡ strong
  strict (first , M.decrease) = refl
  strict (more () , _)

-- Generate a candidate closure by allowing one more intermediate
-- name at a time. Include the loop through that name. For one-cell
-- matrices every nonempty product of loops has the grade of one of
-- its factors. Verification below remains independent of this search.
private
  Cells = List (M.Matrix 1)

  insert : Cells → Cells → Cells
  insert [] ys = ys
  insert (x ∷ xs) ys with C.at? CC.matrix? x ys
  ... | yes _ = insert xs ys
  ... | no _ = insert xs (x ∷ ys)

  compose : Cells → Cells → Cells
  compose [] _ = []
  compose (x ∷ xs) ys = insert (map (M._∙_ x) ys) (compose xs ys)

  via : Fin m → Table m → Table m
  via i t a b = insert (compose (t a i) (insert (compose (t i i) (t i b)) (t i b))) (t a b)

  close : List (Fin m) → Table m → Table m
  close [] t = t
  close (i ∷ is) t = close is (via i t)

saturate : Table m → Table m
saturate {m} = close (names m)

module Edges {m} (direct : Table m) where
  Edge : Fin m → Fin m → Grade → Set
  Edge f h g = At (cell g) (direct f h)

  edge? : ∀ f h g → Dec (Edge f h g)
  edge? f h g = C.at? CC.matrix? (cell g) (direct f h)

-- Finite control plus an arbitrary well-founded order on the input.
-- The target carries accessibility because acyclic calls can introduce
-- unrelated inputs. No bound is required on how far a callback can go.
module Order {X : Set} (R : X → X → Set) (join : Transitive R)
             {m : ℕ} (direct : Table m) where
  open Measure R join
  open Edges direct

  Point = Fin m × X

  Call : Point → Point → Set
  Call (h , y) (f , x) = Acc R y × (Σ Grade λ g → Edge f h g × Holds g x y)

  module Close (table : Table m) where
    Includes : Set
    Includes = ∀ f h → C.All (λ a → At a (table f h)) (direct f h)

    includes? : Dec Includes
    includes? = C.every λ f → C.every λ h →
      C.all? (λ a → C.at? CC.matrix? a (table f h)) (direct f h)

    private
      module Sound (ok : CC.Verify.Composes table × CC.Verify.Decreases table) where
        open SCT.Closure (CC.Verify.certificate table ok)

        Path : Point → Point → Set
        Path (h , y) (f , x) = Acc R y × (Σ Grade λ g → At (cell g) (table f h) × Holds g x y)

        concatenate : Transitive Path
        concatenate {f , x} {i , y} {h , z} (_ , a , e , p) (r , b , d , q) =
          r , M.through a b ,
          subst (λ c → At c (table f h)) (product-cell a b) (closed {f} {i} {h} e d) ,
          chain a b p q

        smaller : ∀ {f x y} → Path (f , y) (f , x) → R y x
        smaller {f} {x} {y} (_ , g , p , h) =
          subst (λ k → Holds k x y) (strict (loops {f} p (loop g))) h

        -- Remove a name from the finite control set. On its next
        -- occurrence, transitivity gives a loop and hence a strictly
        -- smaller input. This is induction on accessible inputs inside
        -- induction on the list of remaining names.
        solve : ∀ ns x → (∀ y → Path y x → At (fst y) ns ⊎ Acc Path y) → Acc Path x
        solve [] x next = below λ y p → only (next y p)
          where
          only : ∀ {y} → At (fst y) [] ⊎ Acc Path y → Acc Path y
          only (inl ())
          only (inr a) = a
        solve (f ∷ ns) x next = solve ns x reduce
          where
          bounce : ∀ y → Path (f , y) x → Acc R y → Acc Path (f , y)
          bounce y p (below sub) = solve ns (f , y) again
            where
            again : ∀ z → Path z (f , y) → At (fst z) ns ⊎ Acc Path z
            again (h , z) q with next (h , z) (concatenate p q)
            ... | inl here = inr (bounce z (concatenate p q) (sub z (smaller q)))
            ... | inl (there i) = inl i
            ... | inr a = inr a

          reduce : ∀ y → Path y x → At (fst y) ns ⊎ Acc Path y
          reduce (h , y) p with next (h , y) p
          ... | inl here = inr (bounce y p (fst p))
          ... | inl (there i) = inl i
          ... | inr a = inr a

        well-founded : WF Path
        well-founded x = solve (names m) x (λ y _ → inl (listed (fst y)))

        accepted : Includes → WF Call
        accepted contains = Data.WellFounded.Measure.sound {R = Call} {S = Path} id
          (λ { {h , y} {f , x} (a , g , i , p) → a , g , contains f h i , p }) well-founded

    terminate : Choice (WF Call)
    terminate with includes? | CC.Verify.verify table
    ... | yes sub | yes ok = hit (Sound.accepted ok sub)
    ... | _ | _ = miss
