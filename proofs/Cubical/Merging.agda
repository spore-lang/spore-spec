{-# OPTIONS --safe --cubical #-}

-- At each step two arguments coalesce, and a fresh argument has
-- no preimage. A nontrivial universe loop is still observable after
-- any number of steps and after transport of the actual result.
module Cubical.Merging where

open import Foundation
open import Cartesian.Faces using (Dim; var; end; diagonal; Cof; restrict)
open import Cartesian.Filling using (Box)
open import Cartesian.Uniform hiding (move)
open import Cartesian.Transition using (Phase; change; at-zero)
open import Cartesian.Stages using (Next; tick; stages; count; score)
open import Cartesian.Free using (module Paths)
open import Cartesian.Directed using (site; step)
open import Cartesian.Collision using (empty)
open import Cartesian.Guarded using (cut; module Model)
open import Cartesian.Traces using (module Trees)
open import Task.Tree using (∅)
open import Cubical.Identity using (Path; PathP; constant)
open import Cubical.Erasure using (Empty)
open import Cubical.Glue using (negation; to-path; distinct-loops; flip-via-id)
open import Cubical.Kernel using (model; module Bridge)
open import Cubical.Singular using (Segment; left; right; line; ends; shrink;
                                    module FamiliesAt; module Detect; module Space)
open import Cubical.FreeProduct using (module Product)
open import Cubical.DirectedArrow using (module Interpretation)

open Box
open Paths stages
open Model model ∅ empty using (delay; request) renaming (done to returned)
open Trees model ∅ empty using (Program; View; module Map; module T)
open Bridge using (funext; path-to-id; id-to-path)
open FamiliesAt using (Context; local; path)
open Detect using (twisted)
module R = Interpretation.Runtime stages Segment ends (λ s → path-to-id (shrink s)) ∅ empty
  using (protected; arrow; module For)

private
  variable
    n m : ℕ

A : Action lzero
F A _ = Bool
move A _ x = false

collapse : ∀ (f : Next n m) → move A f false ≡ move A f true
collapse f = refl

missing : ∀ (f : Next n m) x → ¬ (move A f x ≡ true)
missing f x ()

Label : Bool → Set₁
Label false = Set
Label true = Bool → Set

select : ∀ x → Label x → Set
select _ _ = Bool

D : Segment → Over A (lsuc lzero)
B (D s) _ x = twisted s × Label x
push (D s) _ x (b , y) = b , select x y

private
  ret : ∀ {i} {U : Set i} → U → Program U
  T.observe (ret v) zero = cut
  T.observe (ret v) (suc _) = returned , λ _ → v
  T.truncate (ret v) zero = refl
  T.truncate (ret v) (suc _) = refl

  -- Make the specified path visible definitionally at every
  -- positive depth. Even the paths connecting truncations are kept.
  module EdgePath {i j} {U : Set i} {V : Set j} (f : U → V) (x : U) (y : V)
                  (p : Path (f x) y) where
    old = Map.lift f (ret x)
    new = ret y

    points : ∀ n → Path (T.observe old n) (T.observe new n)
    points zero _ = cut
    points (suc n) r = returned , λ _ → p r

    faces : ∀ n → PathP (λ r → T.drop V n {generic} {end false} {tt}
                                  (points (suc n) r) ≡ points n r)
                       (T.truncate old n) (T.truncate new n)
    faces zero _ = refl
    faces (suc _) _ = refl

    emit : Path old new
    T.observe (emit r) n = points n r
    T.truncate (emit r) n = faces n r

  label : ∀ x → Label x
  label false = Bool
  label true _ = Bool

  cell : Path Bool Bool → ∀ x → Path (select x (label x)) Bool
  cell l false = constant _
  cell l true = l

  bit : (s : Segment) → twisted s
  bit s = subst twisted (path-to-id (shrink s)) true

  start-bit : bit left ≡ true
  start-bit = cong (λ p → subst twisted p true) (path-to-id (Bridge.round-id (refl {x = left})))

  end-bit : bit right ≡ false
  end-bit = path-to-id flip-via-id

module P s = Product.Pi stages (R.protected (D s)) using (answer; along)

-- Every walk offers the same two local applications. At the next
-- merge the path for true remembers the chosen loop of types.
program : Path Bool Bool → ∀ s c → F (R.arrow (D s)) c
P.answer (program l s c) p x = ret (bit s , label x)
P.along (program l s c) p f x =
  EdgePath.emit (push (D s) f x) (bit s , label x) (bit s , Bool) (λ r → bit s , cell l x r)

later : ∀ l s (p : Walk n m) → run (R.arrow (D s)) p (program l s n) ≡ program l s m
later l s stop = refl
later l s (f ▹ p) = later l s p

private
  inspect : ∀ s → View (twisted s × Set) 1 → Set
  inspect s (returned , k) = snd (k tt)
  inspect s (delay , _) = Bool
  inspect s (request () , _)

  image : ∀ s c x (z : View (B (D s) c x) 1) →
          inspect s (Map.go (push (D s) (tick {c}) x) 1 z) ≡ Bool
  image s c x (returned , k) = refl
  image s c x (delay , _) = refl
  image s c x (request () , _)

  module Read (s : Segment) (c : ℕ) (g : F (R.arrow (D s)) c) where
    head : Program (twisted s × Set) → Set
    head z = inspect s (T.observe z 1)

    -- The common target can move while two functions are compared.
    -- Compare the two paths to THAT target instead of fixing it.
    target = head (P.answer {s} g (tick ▹ stop) false)

    route : Bool → Path Bool target
    route x = subst (λ U → Path U target)
      (image s c x (T.observe (P.answer {s} g stop x) 1))
      (λ r → head (P.along {s} g stop tick x r))

    agrees = Path (route false) (route true)

different : ∀ s c → program (constant Bool) s c ≡ program (to-path negation) s c → Empty
different s c e = distinct-loops (subst (Read.agrees s c) e (constant _))

module Run {X} (flags : List (Phase X)) where
  J = count model flags
  module K = R.For J (λ _ → A) (λ θ → D (snd θ)) using (object; whole; module Result; module Reindex)

  module Test (l : Path Bool Bool) =
    K.Result.Global (λ c θ → program l (snd θ) c) (λ p θ → later l (snd θ) p) using (input; retained; section)

  input : ∀ l (φ : Cof X) → Tube K.object (end false) φ
  input l = Test.input l (end false)

  result : ∀ l φ w t → El K.object w t
  result l φ = fill (K.whole (input l φ))

  retained : ∀ l φ w t → result l φ w t ≡ Test.section l w t
  retained l = Test.retained l (end false)

  -- Observe through the boundary theorem, without unfolding
  -- the complete filling construction in every observation.
  module Reading (out : ∀ l (φ : Cof X) w t → El K.object w t)
      (returns : ∀ l φ w t → out l φ w t ≡ Test.section l w t) where
    application : ∀ l φ w t p {d} (u : Walk (site J w) d) x →
      let s = snd (local w t p)
      in P.answer {s} (out l φ w t p) u x ≡ ret (bit s , label x)
    application l φ w t p u x = cong
      (λ (g : El K.object w t) → P.answer {snd (local w t p)} (g p) u x)
      (returns l φ w t)

    same-answers : ∀ l l′ φ w t p {d} (u : Walk (site J w) d) x →
      let s = snd (local w t p) in
      P.answer {s} (out l φ w t p) u x ≡ P.answer {s} (out l′ φ w t p) u x
    same-answers l l′ φ w t p u x =
      trans (application l φ w t p u x) (sym (application l′ φ w t p u x))

    distinct : ∀ φ w t → out (constant Bool) φ w t ≡ out (to-path negation) φ w t → Empty
    distinct φ w t e = different (snd (local w t Space.origin)) (site J w) (cong (λ g → g Space.origin)
      (trans (sym (returns (constant Bool) φ w t)) (trans e (returns (to-path negation) φ w t))))

    -- At any strictly positive depth the bit really changes. This
    -- includes the value at true, even just after a merge.
    observed : ∀ l φ w b p {d} (u : Walk (site J w) d) x n →
      let s = ends b
      in T.observe (P.answer {s} (out l φ w (end b) p) u x) (suc n) ≡
         (returned , λ _ → bit s , label x)
    observed l φ w b p u x n =
      cong (λ z → T.observe z (suc n)) (application l φ w (end b) p u x)

    before : ∀ l φ w p {d} (u : Walk (site J w) d) n →
      T.observe (P.answer {left} (out l φ w (end false) p) u true) (suc n) ≡
      (returned , λ _ → true , label true)
    before l φ w p u n = trans (observed l φ w false p u true n)
      (cong (λ v → returned , λ _ → v , label true) start-bit)

    after : ∀ l φ w p {d} (u : Walk (site J w) d) n →
      T.observe (P.answer {right} (out l φ w (end true) p) u true) (suc n) ≡
      (returned , λ _ → false , label true)
    after l φ w p u n = trans (observed l φ w true p u true n)
      (cong (λ v → returned , λ _ → v , label true) end-bit)

  open Reading result retained public

  module Diagonal (x y : X) (δ : X → Dim ⊤) (merged : δ x ≡ δ y) where
    φ = diagonal (var x) (var y)
    module Q = K.Reindex δ using (module Tubes; comparison; new-wall)

    active : Side (restrict δ φ) generic
    active = cong (Cartesian.Faces.act-dim var) merged

    on-new-side : ∀ l t →
      apply Q.comparison generic {t} refl (result l φ (pull δ generic) t) ≡
      wall (box (Q.Tubes.tube (end false) (input l φ)) generic) t active
    on-new-side l t = Q.new-wall (input l φ) generic t active

-- A single diagonal substitution can trigger arbitrarily many
-- transitions. The same two names detect the newly enabled side.
module Many where
  flags : ℕ → List (Phase ℕ)
  flags zero = []
  flags (suc n) = change (λ _ → var n) at-zero ∷ flags n

  δ : ℕ → Dim ⊤
  δ _ = end false

  from : ∀ n → score (flags n) generic ≡ 0
  from zero = refl
  from (suc n) = from n

  to-stage : ∀ n → score (flags n) (pull δ generic) ≡ n
  to-stage zero = refl
  to-stage (suc n) = cong suc (to-stage n)

  absent : ¬ Side (diagonal (var 0) (var 1)) (generic {X = ℕ})
  absent ()

  module For (n : ℕ) where
    recompute = Run.Diagonal.on-new-side (flags n) 0 1 δ refl
