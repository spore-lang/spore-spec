{-# OPTIONS --safe --without-K #-}

-- The step machines used by Purity.Partial and the infinite
-- programs in the arrow theorem describe the same executions.
-- No finiteness or discreteness premise on the returned value,
-- state space or possible replies.
module Cartesian.Unfold where

open import Foundation
open import Cartesian.Uniform using (generic)
open import Cartesian.Faces using (end)
open import Cartesian.Higher using (Iso; iso)
open import Cartesian.Container using (IsSet; Pos; discrete)
open import Cartesian.Guarded using (cut; module Model)
open import Cartesian.Traces using (module Trees)
open import Cartesian.Leaves using (module Control)
open import Cartesian.Sequencing using (module For)
open import Purity.Partial using (Machine; Step; halt; tick; send)
import Purity.Partial as P
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules; module Derived)

private
  variable
    i j k m : Level
    A : Set i
    B : Set j
    X : Set k
    Y : Set m
    S : Signature

map-step : (A → B) → (X → Y) → Step S A X → Step S B Y
map-step f g (halt a) = halt (f a)
map-step f g (tick x) = tick (g x)
map-step f g (send c h) = send c (g ∘ h)

module Semantics (R : Rules) (S : Signature) (s : IsSet (Command S)) where
  open Model R S s using (done; delay; request; Head; node; module Node)
  open Trees R S s using (View; Program; module T; module Map)
  open Derived R using (funext)
  open Control R S s using (Branch)
  open For R S s using (now; ask) renaming (tick to pause)

  module AtType {i} (A : Set i) where
    Behaviour = Step S A (Program A)
    roll : Behaviour → Program A
    roll (halt x) = now x
    roll (tick z) = pause z
    roll (send c g) = ask c g

    -- Read every continuation under exactly the same head,
    -- transporting only along equalities of command tags.
    private
      module AtHead (z : Program A) (h : Head) (e : fst (T.observe z 1) ≡ h) where
        at : ∀ n → fst (T.observe z (suc n)) ≡ h
        at zero = e
        at (suc n) = trans (cong fst (T.truncate z (suc n))) (at n)
        parts : ∀ n → Pos node h → Branch A n h
        parts n = Node.read (T.observe z (suc n)) (at n)
        coherent : ∀ n r → T.tail A n h {generic} {end false} {tt} (parts (suc n) r) ≡ parts n r
        coherent n = Node.read-map (λ d → T.tail A n d {generic} {end false} {tt})
          (T.observe z (suc (suc n))) (T.observe z (suc n)) (T.truncate z (suc n)) (at (suc n)) (at n)

      module Return (z : Program A) (e : fst (T.observe z 1) ≡ done) where
        open AtHead z done e
        value = parts zero tt
        same : ∀ n r → value ≡ parts n r
        same zero tt = refl
        same (suc n) r = trans (same n r) (sym (coherent n r))

      module Continue (z : Program A) (e : fst (T.observe z 1) ≡ delay) where
        open AtHead z delay e
        next : Program A
        T.observe next n = parts n tt
        T.truncate next n = coherent n tt

      module Respond (z : Program A) c (e : fst (T.observe z 1) ≡ request c) where
        open AtHead z (request c) e
        next : Pos node (request c) → Program A
        T.observe (next r) n = parts n r
        T.truncate (next r) n = coherent n r

      inspect : ∀ z h → fst (T.observe z 1) ≡ h → Behaviour
      inspect z done e = halt (Return.value z e)
      inspect z delay e = tick (Continue.next z e)
      inspect z (request c) e = send c (Respond.next z c e)

      recover : ∀ z h e n → T.observe (roll (inspect z h e)) n ≡ T.observe z n
      recover z h e zero = refl
      recover z done e (suc n) = Node.assemble R _ (T.observe z (suc n)) (AtHead.at z done e n) (Return.same z e n)
      recover z delay e (suc n) = Node.assemble R _ (T.observe z (suc n)) (AtHead.at z delay e n) (λ _ → refl)
      recover z (request c) e (suc n) = Node.assemble R _ (T.observe z (suc n))
        (AtHead.at z (request c) e n) (λ _ → refl)

      fixed : ∀ {n h} (k : Pos node h → Branch A n h) (p : h ≡ h) r →
        Node.read {Y = Branch A n} (h , k) p r ≡ k r
      fixed {n} {h} k p r = cong (λ q → Node.read {Y = Branch A n} (h , k) q r) (discrete node p refl)

    out : Machine S A (Program A)
    out z = inspect z _ refl
    roll-out : ∀ z → roll (out z) ≡ z
    roll-out z = T.Equality.ext A (recover z _ refl)
    out-roll : ∀ t → out (roll t) ≡ t
    out-roll (halt x) = refl
    out-roll (tick z) = cong tick (T.Equality.ext A λ n →
      fixed {n} {delay} (λ _ → T.observe z n) (AtHead.at (pause z) delay refl n) tt)
    out-roll (send c k) = cong (send c) (funext λ r → T.Equality.ext A λ n →
      fixed {n} {request c} (λ u → T.observe (k u) n) (AtHead.at (ask c k) (request c) refl n) r)

    unroll : Iso (Program A) Behaviour
    unroll = iso out roll roll-out out-roll

  private
    layer : ∀ {A : Set i} {X : Set k} n → (X → View A n) → Step S A X → View A (suc n)
    layer n f (halt a) = done , λ _ → a
    layer n f (tick x) = delay , λ _ → f x
    layer n f (send c k) = request c , f ∘ k

    observe : ∀ {A : Set i} {X : Set k} n (f : X → Program A) (d : Step S A X) →
      T.observe (AtType.roll A (map-step id f d)) (suc n) ≡ layer n (λ x → T.observe (f x) n) d
    observe n f (halt x) = refl
    observe n f (tick x) = refl
    observe n f (send c k) = refl

  module From {i k} {A : Set i} {X : Set k} (m : Machine S A X) where
    open AtType A using (roll; out; roll-out; out-roll)
    prefix : ∀ n → X → View A n
    prefix zero _ = cut
    prefix (suc n) x = layer n (prefix n) (m x)
    shorter : ∀ n x → T.drop A n {generic} {end false} {tt} (prefix (suc n) x) ≡ prefix n x
    shorter zero x = refl
    shorter (suc n) x with m x
    ... | halt a = refl
    ... | tick y = cong (delay ,_) (funext λ _ → shorter n y)
    ... | send c k = cong (request c ,_) (funext λ u → shorter n (k u))

    run : X → Program A
    T.observe (run x) n = prefix n x
    T.truncate (run x) n = shorter n x

    equation : ∀ x → out (run x) ≡ map-step id run (m x)
    equation x = trans (cong out (T.Equality.ext A λ { zero → refl ; (suc n) → sym (observe n run (m x)) }))
      (out-roll (map-step id run (m x)))

    -- No choice of comparison paths is required from the machine.
    unique : (f : X → Program A) → (∀ x → out (f x) ≡ map-step id f (m x)) → f ≡ run
    unique f h = funext λ x → T.Equality.ext A λ n → finite n x
      where
        finite : ∀ n x → T.observe (f x) n ≡ prefix n x
        finite zero x = refl
        finite (suc n) x = trans (cong (λ z → T.observe z (suc n)) (trans (sym (roll-out (f x))) (cong roll (h x))))
          (trans (observe n f (m x)) (cong (λ g → layer n g (m x)) (funext (finite n))))

  module Final {i} (A : Set i) where
    open AtType A using (out)
    open From out using (run; unique)
    rebuild : ∀ z → run z ≡ z
    rebuild z = cong (λ h → h z) (sym (unique id λ x → plain (out x)))
      where
        plain : ∀ d → d ≡ map-step id id d
        plain (halt a) = refl
        plain (tick x) = refl
        plain (send c k) = refl

  -- Any map of states with this one-step law preserves the
  -- existing adaptive experiments, including a stop at a request.
  module Compare {i j k m} {A : Set i} {B : Set j} {X : Set k} {Y : Set m}
      (a : Machine S A X) (b : Machine S B Y) (f : A → B) (g : X → Y)
      (law : ∀ x → b (g x) ≡ map-step f g (a x)) where
    private
      data Graph (x : X) : Y → Set (k ⊔ m) where
        related : Graph x (g x)
      values : A → B → Set j
      values x y = f x ≡ y
      same : ∀ (d : Step S A X) → P.Match values Graph d (map-step f g d)
      same (halt x) = P.end refl
      same (tick x) = P.silent related
      same (send c k) = P.same-request c (λ _ → related)
      sim : ∀ {x y} → Graph x y → P.Match values Graph (a x) (b y)
      sim {x} related = subst (P.Match values Graph (a x)) (sym (law x)) (same (a x))
    probes : ∀ p x → P.Agrees values (P.observe p a x) (P.observe p b (g x))
    probes p x = P.Simulation.compatible a b values Graph sim p related

  module Experiments {i k} {A : Set i} {X : Set k} (m : Machine S A X) where
    module F = From m using (run; equation)
    open Compare m (AtType.out A) id F.run F.equation public using (probes)
    agrees : ∀ p x → P.observe p m x ≡ P.observe p (AtType.out A) (F.run x)
    agrees p x = equal (probes p x)
      where
        equal : ∀ {a b : P.Observation S A} → P.Agrees _≡_ a b → a ≡ b
        equal P.both-cut = refl
        equal (P.both-return e) = cong P.result e
        equal (P.both-delay h) = cong P.delay (equal h)
        equal (P.both-send c h) = cong (P.event c) (equal h)

  module Relabel {i j} {A : Set i} {B : Set j} (f : A → B) where
    module X = AtType A using (Behaviour; out; roll; roll-out)
    module Y = AtType B using (out; roll; out-roll)
    open Map f using (lift)
    private
      commutes : ∀ d → lift (X.roll d) ≡ Y.roll (map-step f lift d)
      commutes (halt a) = T.Equality.ext B λ { zero → refl ; (suc n) → refl }
      commutes (tick z) = T.Equality.ext B λ { zero → refl ; (suc n) → refl }
      commutes (send c k) = T.Equality.ext B λ { zero → refl ; (suc n) → refl }
    step : ∀ z → Y.out (lift z) ≡ map-step f lift (X.out z)
    step z = trans (cong Y.out (trans (cong lift (sym (X.roll-out z))) (commutes (X.out z))))
      (Y.out-roll (map-step f lift (X.out z)))
    open Compare X.out Y.out f lift step public using (probes)
