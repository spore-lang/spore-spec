{-# OPTIONS --safe --without-K #-}

-- Calculate ALL iterated identity types of a sequential limit.
-- The dimension of a comparison is independent of observation depth.
-- Every stage path and every comparison between adjacent paths is
-- retained. In particular no lifting hypothesis is needed here.
module Cartesian.Higher where

open import Foundation
import Cartesian.Coherence as Coherence
open import PathRules using (Rules; module Derived)

private
  variable
    i j k : Level
    A : Set i
    B : Set j
    C : Set k

record Iso (A : Set i) (B : Set j) : Set (i ⊔ j) where
  constructor iso
  field
    encode : A → B
    decode : B → A
    back : ∀ a → decode (encode a) ≡ a
    forth : ∀ b → encode (decode b) ≡ b
open Iso public

id-iso : Iso A A
id-iso = iso id id (λ _ → refl) (λ _ → refl)

inverse : Iso A B → Iso B A
inverse e = iso (decode e) (encode e) (forth e) (back e)

compose : Iso A B → Iso B C → Iso A C
encode (compose e d) = encode d ∘ encode e
decode (compose e d) = decode e ∘ decode d
back (compose e d) a = trans (cong (decode e) (back d (encode e a))) (back e a)
forth (compose e d) c = trans (cong (encode d) (forth e (decode d c))) (forth d c)

-- Change an entire family of fibres without changing its base.
over : ∀ {X : Set i} {A : X → Set j} {B : X → Set k} →
       (∀ x → Iso (A x) (B x)) → Iso (Σ X A) (Σ X B)
encode (over e) (x , a) = x , encode (e x) a
decode (over e) (x , b) = x , decode (e x) b
back (over e) (x , a) = cong (x ,_) (back (e x) a)
forth (over e) (x , b) = cong (x ,_) (forth (e x) b)

module FunctionSpace (R : Rules) where
  open Derived R using (funext)
  open Coherence.Functions R using (module Paths)

  each : ∀ {X : Set i} {A : X → Set j} {B : X → Set k} →
         (∀ x → Iso (A x) (B x)) → Iso (∀ x → A x) (∀ x → B x)
  encode (each e) f x = encode (e x) (f x)
  decode (each e) g x = decode (e x) (g x)
  back (each e) f = funext λ x → back (e x) (f x)
  forth (each e) g = funext λ x → forth (e x) (g x)

  -- The inverse evaluates the specified path at each argument.
  pointwise : ∀ {X : Set i} {A : X → Set j} (f g : ∀ x → A x) →
              Iso (∀ x → f x ≡ g x) (f ≡ g)
  encode (pointwise f g) p = fst (Paths.realize f p)
  decode (pointwise f g) = Paths.point f
  back (pointwise f g) p = funext (snd (Paths.realize f p))
  forth (pointwise f g) e = Paths.unique f _ _ (snd (Paths.realize f (Paths.point f e)))

private
  close : ∀ {x y z w : A} → x ≡ y → z ≡ w → x ≡ z → y ≡ w
  close a b p = trans (sym a) (trans p b)

  cancel : ∀ {x y z w : A} (a : x ≡ y) (b : z ≡ w) {p q : x ≡ z} →
           close a b p ≡ close a b q → p ≡ q
  cancel refl refl {p} {q} e = trans (sym (trans-refl p)) (trans e (trans-refl q))

  retract : (f : A → B) (g : B → A) (a : ∀ v → g (f v) ≡ v) →
            ∀ {x y} (p : x ≡ y) → close (a x) (a y) (cong g (cong f p)) ≡ p
  retract f g a {x} refl = at-id (a x)
    where
      at-id : ∀ {i} {U : Set i} {v w : U} (e : v ≡ w) → close e e refl ≡ refl
      at-id refl = refl

paths : (e : Iso A B) (x y : A) → Iso (x ≡ y) (encode e x ≡ encode e y)
paths {A = A} {B} e x y = iso (cong f) inv left right
  where
    f = encode e
    g = decode e
    inv : f x ≡ f y → x ≡ y
    inv p = close (back e x) (back e y) (cong g p)
    left : ∀ p → inv (cong f p) ≡ p
    left = retract f g (back e)
    inject : ∀ {p q : f x ≡ f y} → inv p ≡ inv q → p ≡ q
    inject {p} {q} h =
      trans (sym (retract g f (forth e) p))
        (trans (cong (λ v → close (forth e _) (forth e _) (cong f v))
                      (cancel (back e x) (back e y) {cong g p} {cong g q} h))
               (retract g f (forth e) q))
    right : ∀ p → cong f (inv p) ≡ p
    right p = inject (left (inv p))

record Sequence (i : Level) : Set (lsuc i) where
  constructor seq
  field
    V : ℕ → Set i
    d : ∀ n → V (suc n) → V n
open Sequence public

record Thread (D : Sequence i) : Set i where
  constructor thread
  field
    part : ∀ n → V D n
    edge : ∀ n → d D n (part (suc n)) ≡ part n
open Thread public

-- A comparison at the next depth must specialize to the one below
-- after moving both endpoints along their specified truncations.
between : {D : Sequence i} → Thread D → Thread D → Sequence i
V (between x y) n = part x n ≡ part y n
d (between {D = D} x y) n p = close (edge x n) (edge y n) (cong (d D n) p)

-- If the space of all targets with their comparison is contractible,
-- the comparisons describe precisely the identity type. Normalize
-- the contraction at its center before deriving the round trips.
module Identity {i j} {A : Set i} (x : A) (E : A → Set j) (center : E x)
                (shrink : ∀ z → _≡_ {A = Σ A E} (x , center) z) where
  private
    Total = Σ A E
    point : Total
    point = x , center
    contract : ∀ z → point ≡ z
    contract z = trans (sym (shrink point)) (shrink z)

    out : ∀ {y} → x ≡ y → E y
    out refl = center
    read : ∀ {y} → E y → x ≡ y
    read {y} h = cong fst (contract (y , h))
    beta : ∀ {y} (p : x ≡ y) → read (out p) ≡ p
    beta refl = cong (cong fst) (sym-trans (shrink point))

    compute : ∀ {z : Total} (p : point ≡ z) → out (cong fst p) ≡ snd z
    compute refl = refl

  code : (y : A) → Iso (x ≡ y) (E y)
  code y = iso out read beta (λ h → compute (contract (y , h)))

module Paths (R : Rules) {i} {D : Sequence i} (x : Thread D) where
  open Derived R using (funext)
  private
    base : ∀ {i} {U : Set i} {a b : U} (e : a ≡ b) → close e e refl ≡ refl
    base refl = refl

    center : Thread (between x x)
    part center n = refl
    edge center n = base (edge x n)

    -- Path induction twice: first on all vertices together, then
    -- on the paths in the squares. The latter can be nontrivial.
    Total = Σ (Thread D) λ y → Thread (between x y)
    Graph = ∀ n → Σ (V D n) (part x n ≡_)
    orig : Graph
    orig n = part x n , refl

    single : ∀ n (z : Σ (V D n) (part x n ≡_)) → orig n ≡ z
    single n (_ , refl) = refl

    face : ∀ {i} {U : Set i} {a b : U} (e : a ≡ b) →
           (z : Σ (a ≡ b) λ p → close e p refl ≡ refl) → (e , base e) ≡ z
    face refl (_ , refl) = refl

    Square : Graph → ℕ → Set i
    Square g n = Σ (d D n (fst (g (suc n))) ≡ fst (g n)) λ p →
      close (edge x n) p (cong (d D n) (snd (g (suc n)))) ≡ snd (g n)

    assemble : (g : Graph) → (∀ n → Square g n) → Total
    assemble g a = thread (λ n → fst (g n)) (λ n → fst (a n)) ,
                   thread (λ n → snd (g n)) (λ n → snd (a n))

    join : ∀ g → orig ≡ g → (a : ∀ n → Square g n) → (x , center) ≡ assemble g a
    join .orig refl a = cong (assemble orig) (funext λ n → face (edge x n) (a n))

    shrink : ∀ z → (x , center) ≡ z
    shrink (y , h) = join g (funext λ n → single n (g n)) (λ n → edge y n , edge h n)
      where g = λ n → part y n , part h n

  code : (y : Thread D) → Iso (x ≡ y) (Thread (between x y))
  code = Identity.code x (λ y → Thread (between x y)) center shrink

  component : ∀ {y} (p : x ≡ y) n → part (encode (code y) p) n ≡ cong (λ a → part a n) p
  component refl n = refl

-- Use actual endpoints in the current type, not already flattened
-- observation lists. Parallel paths at one step are legitimate new
-- endpoints at the next. A single recursive theorem covers every n.
module Globe {i} (T : Set i) where
  record Origin : Set i where
    constructor origin

  Boundary : ℕ → Set i
  Cell : ∀ n → Boundary n → Set i
  Boundary zero = Origin
  Boundary (suc n) = Σ (Boundary n) λ b → Cell n b × Cell n b
  Cell zero _ = T
  Cell (suc n) (b , x , y) = x ≡ y

  Contractible : Set i → Set i
  Contractible U = Σ U λ z → ∀ a → z ≡ a

  -- Coherence of choices in a fibre, relative to the same query.
  -- Contractibility here is never assumed of an answer type.
  all-orders : Contractible T → ∀ n b → Contractible (Cell n b)
  all-orders h zero b = h
  all-orders h (suc n) (b , x , y) = point , unique
    where
      path = snd (all-orders h n b)
      point = trans (sym (path x)) (path y)
      unique-at : ∀ z (p : x ≡ z) → trans (sym (path x)) (path z) ≡ p
      unique-at .x refl = sym-trans (path x)
      unique : ∀ p → point ≡ p
      unique = unique-at y

module Image {i j} {A : Set i} {B : Set j} (f : A → B) where
  module U = Globe A
  module V = Globe B
  boundary : ∀ n → U.Boundary n → V.Boundary n
  cell : ∀ n b → U.Cell n b → V.Cell n (boundary n b)
  boundary zero _ = V.origin
  boundary (suc n) (b , x , y) = boundary n b , cell n b x , cell n b y
  cell zero _ = f
  cell (suc n) (b , x , y) = cong (cell n b)

module Fibre {i j} {A : Set i} {B : Set j} (e : Iso A B) (b : B) where
  Choices = Σ A (λ x → encode e x ≡ b)
  open Globe Choices public

  center : Choices
  center = decode e b , forth e b

  private
    join : ∀ {x y} {p : encode e x ≡ b} {q : encode e y ≡ b} (h : x ≡ y) →
           cong (encode e) h ≡ trans p (sym q) → _≡_ {A = Choices} (x , p) (y , q)
    join {x} {p = p} {q} refl h = cong (x ,_) (cancel-out p q h)
      where
        cancel-out : ∀ {v w : B} (a c : v ≡ w) → refl ≡ trans a (sym c) → a ≡ c
        cancel-out a refl u = trans (sym (trans-refl a)) (sym u)

    shrink : ∀ z → center ≡ z
    shrink (x , p) = join (decode r u) (forth r u)
      where
        r = paths e (decode e b) x
        u = trans (forth e b) (sym p)

  coherent : ∀ n b → Contractible (Cell n b)
  coherent = all-orders (center , shrink)

-- Reindex the base of a dependent pair through an equivalence.
-- The left round trip needs the triangle, supplied by the entire
-- contracting fibre rather than by a choice of its first projection.
rebase : (e : Iso A B) (P : B → Set k) → Iso (Σ A (P ∘ encode e)) (Σ B P)
encode (rebase e P) (x , p) = encode e x , p
decode (rebase e P) (y , q) = decode e y , subst P (sym (forth e y)) q
back (rebase e P) (x , p) =
  cong restore (snd (H.coherent zero H.origin) (x , refl))
  where
    module H = Fibre e (encode e x)
    restore : H.Choices → Σ _ (P ∘ encode e)
    restore (z , q) = z , subst P (sym q) p
forth (rebase {B = B} e P) (y , q) = restore (forth e y) q
  where
    restore : ∀ {z y : B} (p : z ≡ y) (v : P y) →
              _≡_ {A = Σ B P} (z , subst P (sym p) v) (y , v)
    restore refl _ = refl

module Cells (R : Rules) {i} (T : Set i) (D : Sequence i) (base : Iso T (Thread D)) where
  open Globe T public using (Origin; origin; Boundary; Cell)
  diagram : ∀ n → Boundary n → Sequence i
  classify : ∀ n b → Iso (Cell n b) (Thread (diagram n b))
  diagram zero b = D
  diagram (suc n) (b , x , y) = between (encode (classify n b) x) (encode (classify n b) y)
  classify zero _ = base
  classify (suc n) (b , x , y) =
    compose (paths (classify n b) x y) (Paths.code R _ _)
