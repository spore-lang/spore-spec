{-# OPTIONS --safe --without-K #-}

-- A computation whose leaves are compatible cells is the same
-- as compatible computations, provided the index is connected.
-- Connectedness controls only the discrete command at each step.
module Cartesian.TraceLimit where

open import Foundation
open import Cartesian.Faces using (end)
open import Cartesian.Uniform using (generic; Line; El; res)
open import Cartesian.Dependent using (Family; Fib; push)
open import Cartesian.Container using (IsSet; Pos)
open import Cartesian.Descent hiding (root; join)
open import Cartesian.RuntimeArrow using (module Runtime; module TraceMap; module TraceLaws)
open import Cartesian.Guarded using (cut; module Model)
open import Cartesian.Higher using (Iso; iso)
open import PathRules using (Rules; module Derived)
open import Task.Tree using (Signature; Command)

-- Use actual observation types and truncations, also on the
-- individual cells. The dummy index has no transitions of its own.
private
  unit-line : Line ⊤ lzero
  El unit-line _ _ = ⊤
  res unit-line _ _ = id

  flat : ∀ {i} → Set i → Family unit-line i
  Fib (flat U) _ _ _ = U
  push (flat U) _ _ _ = id

module Trees (R : Rules) (S : Signature) (commands : IsSet (Command S)) where
  open Model R S commands
  open Derived R using (funext)
  module T {i} (U : Set i) = Runtime R S commands (flat U)
  module Map {i j} {U : Set i} {V : Set j} (f : U → V) =
    TraceMap R S commands (flat U) (flat V) {generic} {end false} {tt} {generic} {end false} {tt} f

  View : ∀ {i} → Set i → ℕ → Set i
  View U n = T.View U n generic (end false) tt

  Program : ∀ {i} → Set i → Set i
  Program U = T.Trace U generic (end false) tt

  module ActualAt {X i j} {A : Line X i} (B : Family A j) w t x where
    module Actual = Runtime R S commands B
    U = Fib B w t x
    module Read = TraceMap R S commands B (flat U) {w} {t} {x} {generic} {end false} {tt} id
    module Write = TraceMap R S commands (flat U) B {generic} {end false} {tt} {w} {t} {x} id
    representation : Iso (Actual.Trace w t x) (Program U)
    representation = iso Read.lift Write.lift
      (TraceLaws.Round.exact R S commands B (flat U) {w} {t} {x} {generic} {end false} {tt} id id (λ _ → refl))
      (TraceLaws.Round.exact R S commands (flat U) B {generic} {end false} {tt} {w} {t} {x} id id (λ _ → refl))

  -- Evaluate one projected trace before or after a Cartesian
  -- restriction. This compares actual traces, including requests.
  module Project {X i j l} {A : Line X i} (B : Family A j) {w v : Cartesian.Uniform.World X}
                 (f : Cartesian.Uniform._⇒_ w v) {t u}
                 (e : Cartesian.Faces.act-dim (Cartesian.Uniform.ren f) t ≡ u)
                 {x y} (p : res A f e x ≡ y) {Z : Set l} (g : Fib B v u y → Z) where
    module M = Runtime R S commands B
    module O = ActualAt B w t x
    module N = ActualAt B v u y
    module P = Map (g ∘ push B f e p)
    module Q = Map g

    exact : ∀ c → Q.lift (N.Read.lift (push M.computation f e p c)) ≡ P.lift (O.Read.lift c)
    exact c = T.Equality.ext Z λ n → lemma n (M.observe c n)
      where
        lemma : ∀ n (z : M.View n w t x) →
          Q.go n (N.Read.go n (push (M.stage n) f e p z)) ≡ P.go n (O.Read.go n z)
        lemma zero z = refl
        lemma (suc n) (done , k) = refl
        lemma (suc n) (delay , k) = cong (delay ,_) (funext λ r → lemma n (k r))
        lemma (suc n) (request q , k) = cong (request q ,_) (funext λ r → lemma n (k r))

  module For {i j} {G : Graph i} (conn : Connected G)
             (D : Diagram G j) (c : Concrete D) where
    open Connected conn using (root; join)
    open Diagram D using () renaming (Obj to Y; Face to Z; Limit to L; out to u; into to v)
    open Sets R
    module E = Sets.For R c

    views : ℕ → Diagram G j
    Obj (views n) a = View (Y a) n
    Face (views n) e = View (Z e) n
    out (views n) e = Map.go (u e) n
    into (views n) e = Map.go (v e) n

    programs : Diagram G j
    Obj programs a = Program (Y a)
    Face programs e = Program (Z e)
    out programs e = Map.lift (u e)
    into programs e = Map.lift (v e)

    module Cells {l} {U : Set l} (s : IsSet U) = T.Cubes U (λ _ _ _ → s)

    concrete : ∀ n → Concrete (views n)
    objects (concrete n) a = Cells.views (objects c a) n generic (end false) tt
    faces (concrete n) e = Cells.views (faces c e) n generic (end false) tt

    complete : Concrete programs
    objects complete a = Cells.traces (objects c a) generic (end false) tt
    faces complete e = Cells.traces (faces c e) generic (end false) tt

    get : ∀ a → L → Y a
    get a l = fst l a

    project : ∀ n → View L n → Limit (views n)
    fst (project n z) a = Map.go (get a) n z
    snd (project zero z) a b e = refl
    snd (project (suc n) (done , k)) a b e = cong (done ,_) (funext λ p → snd (k p) a b e)
    snd (project (suc n) (delay , k)) a b e =
      cong (delay ,_) (funext λ p → snd (project n (k p)) a b e)
    snd (project (suc n) (request q , k)) a b e =
      cong (request q ,_) (funext λ p → snd (project n (k p)) a b e)

    -- In the connected diagram every computation has the same
    -- head. For each reply, extract a compatible diagram again.
    module Split (n : ℕ) (z : Limit (views (suc n))) where
      h = fst (fst z root)
      shape : ∀ a → fst (fst z a) ≡ h
      shape = join (λ a → fst (fst z a)) (λ {a} {b} e → cong fst (snd z a b e))

      next : Head → Diagram G j
      Obj (next s) a = Fib (T.branch (Y a) n s) generic (end false) tt
      Face (next s) e = Fib (T.branch (Z e) n s) generic (end false) tt
      out (next s) e = Map.part (u e) n s
      into (next s) e = Map.part (v e) n s

      leaf : ∀ s → s ≡ h → Pos node s → Limit (next s)
      fst (leaf s refl p) a = Node.read (fst z a) (shape a) p
      snd (leaf s refl p) a b e =
        trans (Node.read-map (Map.part (u e) n) (fst z a) _ (snd z a b e)
                (shape a) (shape b) p)
          (sym (Node.read-map (Map.part (v e) n) (fst z b) _ refl (shape b) (shape b) p))

    Builds : (n : ℕ) → Limit (views n) → Set (i ⊔ j)
    Builds n z = Σ (View L n) λ t → ∀ a → fst (project n t) a ≡ fst z a

    build : ∀ n z → Builds n z
    build zero z = cut , λ _ → refl
    build (suc n) z = assemble H.h refl
      where
        module H = Split n z
        proof : ∀ a s (p : s ≡ H.h) → ∀ l → fst (H.leaf s p l) a ≡
          Node.read (fst z a) (trans (H.shape a) (sym p)) l
        proof a s refl l = cong (λ q → Node.read (fst z a) q l)
          (Cartesian.Container.discrete node (H.shape a) (trans (H.shape a) refl))
        assemble : ∀ s → s ≡ H.h → Builds (suc n) z
        assemble done e = (done , H.leaf done e) ,
          λ a → Node.assemble R _ (fst z a) (trans (H.shape a) (sym e)) (proof a done e)
        assemble delay e = (delay , λ p → fst (build n (H.leaf delay e p))) ,
          λ a → Node.assemble R _ (fst z a) (trans (H.shape a) (sym e))
            (λ p → trans (snd (build n (H.leaf delay e p)) a) (proof a delay e p))
        assemble (request q) e = (request q , λ p → fst (build n (H.leaf (request q) e p))) ,
          λ a → Node.assemble R _ (fst z a) (trans (H.shape a) (sym e))
            (λ p → trans (snd (build n (H.leaf (request q) e p)) a) (proof a (request q) e p))

    -- Equality at every cell reflects equality of observations.
    separate : ∀ n (x y : View L n) → (∀ a → fst (project n x) a ≡ fst (project n y) a) → x ≡ y
    separate zero x y p = refl
    separate (suc n) (h , k) (s , l) p with cong fst (p root)
    ... | refl = cong (h ,_) (funext λ r → again h (k r) (l r) (λ a →
      Node.read-map (Map.part (get a) n) (h , k) _ (p a) refl refl r))
      where
        again : ∀ s (x y : Fib (T.branch L n s) generic (end false) tt) →
          (∀ a → Map.part (get a) n s x ≡ Map.part (get a) n s y) → x ≡ y
        again done x y = E.ext {x} {y}
        again delay x y = separate n x y
        again (request _) x y = separate n x y

    finite : ∀ n → Iso (View L n) (Limit (views n))
    finite n = iso (project n) (λ z → fst (build n z))
      (λ t → separate n (fst (build n (project n t))) t (snd (build n (project n t))))
      (λ z → Sets.For.ext R (concrete n) {project n (fst (build n z))} {z} (snd (build n z)))

    -- Each projection commutes with forgetting, so the inverse at
    -- each depth yields the required truncation paths as well.
    layer : ∀ n → Limit programs → Limit (views n)
    fst (layer n z) a = T.observe (fst z a) n
    snd (layer n z) a b e = cong (λ c → T.observe c n) (snd z a b e)

    read : Program L → Limit programs
    fst (read z) a = Map.lift (get a) z
    snd (read z) a b e = T.Equality.ext (Z e) λ n → snd (project n (T.observe z n)) a b e

    write : Limit programs → Program L
    write z = record
      { observe = λ n → fst (build n (layer n z))
      ; truncate = λ n → separate n (T.drop L n (fst (build (suc n) (layer (suc n) z))))
            (fst (build n (layer n z))) λ a →
      trans (sym (Map.square (get a) n (fst (build (suc n) (layer (suc n) z)))))
        (trans (cong (T.drop (Y a) n) (snd (build (suc n) (layer (suc n) z)) a))
          (trans (T.truncate (fst z a) n) (sym (snd (build n (layer n z)) a))))
      }

    whole : Iso (Program L) (Limit programs)
    whole = iso read write
      (λ z → T.Equality.ext L λ n →
        separate n (T.observe (write (read z)) n) (T.observe z n) (snd (build n (layer n (read z)))))
      (λ z → Sets.For.ext R complete {read (write z)} {z} λ a →
        T.Equality.ext (Y a) λ n → snd (build n (layer n z)) a)
