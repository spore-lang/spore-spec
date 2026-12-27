{-# OPTIONS --safe --without-K #-}

-- The very same target bit selects different fibres at opposite ends.
-- One branch runs the recursive store. The other cannot return.
module Cartesian.ArrowExamples where

open import Foundation
open import Cartesian.Argument using (Domain)
open import Cartesian.Container using (IsSet)
open import Cartesian.Dependent
open import Cartesian.Execution using (module Focus)
open import Cartesian.Faces
open import Cartesian.Filling using (Box)
open import Cartesian.Guarded using (module Model; cut)
open import Cartesian.GuardedExamples using (bits; bits-kan; label; twice; lawful; sub-law)
open import Cartesian.RuntimeArrow using (module Runtime; module Substitute)
open import Cartesian.StoreExamples using (module Example)
open import Cartesian.Uniform hiding (move)
open import PathRules using (Rules; module Derived)
open import Task.Tree using (∅; Signature; Command)
import Purity.Partial as P
open Box

private
  void : IsSet ⊥
  void {()} p q

  bits-set : IsSet Bool
  bits-set {false} {false} refl refl = refl
  bits-set {true} {true} refl refl = refl

  cancel : ∀ {i} (C : Bool → Set i) {x y z} (e : x ≡ y) (p : y ≡ z) (q : x ≡ z)
           (v : C x) → subst C p (subst C e v) ≡ subst C q v
  cancel C refl p q v = cong (λ h → subst C h v) (bits-set p q)

-- The two fibres can be arbitrary types. Only the tag used to
-- select a fibre is a set. The protocol is independent of that tag.
module ByBit (R : Rules) (S : Signature) (commands : IsSet (Command S))
             {i} (Value : Bool → Set i) where
  module Cube (X : Set) where
    A : Line X lzero
    A = bits

    tag : ∀ {w v : World X} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u)
          {x y} → res A f {t} e x ≡ y → label t x ≡ label u y
    tag f {t} {u} e {x} p = trans (sym (twice u (label t x))) (cong (label u) p)

    B : Family A i
    Fib B _ t x = Value (label t x)
    push B f {t} e {x} p = subst Value (tag f {t} e {x} p)

    module T = Runtime R S commands B
    module Discrete (a : Section A) where
      name : ∀ w t → Bool
      name w t = label t (val a w t)

      edge : ∀ w t u → name w t ≡ name w u
      edge w t u = trans (sym (loc t)) (loc u)
        where
          z = var (bound tt)
          loc : ∀ v → name (fresh w) z ≡ name w v
          loc v = tag (use {w = w} v) {z} refl {val a (fresh w) z} (moves a (use {w = w} v) {z} refl)

      route : ∀ {w v} (f : w ⇒ v) {t u} → act-dim (ren f) t ≡ u → name w t ≡ name v u
      route {w} f {t} e = tag f {t} e {val a w t} (moves a f {t} e)

      laws : Laws (along B a)
      unit laws w t x = cong (λ p → subst Value p x) (bits-set (route (keep w) {t} (id-dim t)) refl)
      comp laws f g {t} {u} p q x = cancel Value (route f {t} p) (route g {u} q)
        (route (chain f g) {t} (join-coord f g {t} p q)) x

      K : Kan (along B a)
      fill (K {r} b) w t = subst Value (edge w (start r w) t) (cap (box b w))
      same (K {r} b) w = cong (λ p → subst Value p (cap (box b w)))
        (bits-set (edge w (start r w) (start r w)) refl)
      on-wall (K {r} {φ} b) w t h =
        trans (cong (subst Value (edge w (start r w) t)) (sym (trans (wall-at (start r w)) (attach (box b w) h))))
              (trans (cancel Value (path (start r w)) (edge w (start r w) t) (path t) value) (wall-at t))
        where
          z = var (bound tt)
          value = wall (box b (fresh w)) z (extend φ w h)
          path : ∀ v → name (fresh w) z ≡ name w v
          path v = tag (use {w = w} v) {z} refl {val a (fresh w) z} (moves a (use {w = w} v) {z} refl)
          wall-at : ∀ v → subst Value (path v) value ≡ wall (box b w) v h
          wall-at v = wall-res b (use v) {z} refl (extend φ w h) h
      natural (K {r} b) {w} {v} f {t} {u} e =
        trans (cancel Value (edge w (start r w) t) (route f {t} e) q x)
          (trans (sym (cancel Value p (edge v (start r v) u) q x))
                 (cong (subst Value (edge v (start r v) u)) (base-res b f)))
        where
          x = cap (box b w)
          p = route f {start r w} (at-source f r)
          q = trans p (edge v (start r v) u)

      stable : Preserves (T.Along.unchanged a K) K K
      stable {r} m w {t} refl = cong (subst Value (edge w (start r w) t)) (caps m w)

    domain : Domain A
    Domain.law domain = lawful
    Domain.K domain = bits-kan
    Domain.local domain _ = bits-kan
    Domain.stable domain w = sub-law (env w)

  module ChangeCube {X Y} (δ : X → Dim Y) where
    open Cube X
    module Other = Cube Y
    module U = Substitute R S commands B δ

    module Pure = U.Stability Discrete.K Other.Discrete.K

    private
      same-transport : ∀ {x y : Bool} {m n : Value x} {p q : x ≡ y} →
                       m ≡ n → subst Value p m ≡ subst Value q n
      same-transport {m = m} {p = p} {q} refl = cong (λ e → subst Value e m) (bits-set p q)

    direct : Pure.Direct
    direct a moves′ {end _} m w refl = same-transport (caps m w)
    direct a moves′ {var _} m w refl = same-transport (caps m w)

    module Apply {r φ} (b : Boundary T.computation r φ) (s : Dim X) (x : Input A s) where
      module F = U.Uniform domain Other.domain (sub-law δ) Discrete.K Other.Discrete.K
        Discrete.stable Other.Discrete.stable b s x
      substitute = F.substitute direct

module Demo (R : Rules) where
  module Store = Example R
  open Model R ∅ void using (done; delay; request)
  open Derived R using (funext)

  Value : Bool → Set
  Value true = Store.F.State
  Value false = ⊥

  open ByBit.Cube R ∅ void Value Bool

  -- True runs the allocating machine from the empty heap. False loops
  -- silently and has no possible return value.
  State : Bool → Set
  State true = Store.F.State
  State false = ⊤

  start-state : ∀ b → State b
  start-state true = Store.initial id
  start-state false = tt

  step : ∀ b → P.Machine ∅ (Value b) (State b)
  step true = Store.F.step
  step false _ = P.tick tt

  initial : ∀ {b c} (q : b ≡ c) → subst State q (start-state b) ≡ start-state c
  initial refl = refl

  align-halt : ∀ {b c} (q : b ≡ c) {z v} → step b z ≡ P.halt v →
               step c (subst State q z) ≡ P.halt (subst Value q v)
  align-halt refl r = r

  align-tick : ∀ {b c} (q : b ≡ c) {z k} → step b z ≡ P.tick k →
               step c (subst State q z) ≡ P.tick (subst State q k)
  align-tick refl r = r

  module Run (w : World Bool) (t : Coord w) (x : Bool) where
    b = label t x

    at-depth : ∀ n → State b → T.View n w t x
    at-depth zero _ = cut
    at-depth (suc n) z with step b z
    ... | P.halt v = done , λ _ → v
    ... | P.tick k = delay , λ _ → at-depth n k
    ... | P.send () _

    drop-law : ∀ n z → T.drop n (at-depth (suc n) z) ≡ at-depth n z
    drop-law zero z = refl
    drop-law (suc n) z with step b z
    ... | P.halt v = refl
    ... | P.tick k = cong (delay ,_) (funext λ _ → drop-law n k)
    ... | P.send () _

    closure : T.Trace w t x
    T.observe closure n = at-depth n (start-state b)
    T.truncate closure n = drop-law n (start-state b)

    readback : ∀ n → T.View n w t x → P.Observation ∅ (Value b)
    readback zero _ = P.cut
    readback (suc n) (done , k) = P.result (k tt)
    readback (suc n) (delay , k) = P.delay (readback n (k tt))
    readback (suc n) (request () , _)

    agrees : ∀ n z → readback n (at-depth n z) ≡ P.observe (P.silent-probe n) (step b) z
    agrees zero z = refl
    agrees (suc n) z with step b z
    ... | P.halt v = refl
    ... | P.tick k = cong P.delay (agrees n k)
    ... | P.send () _

  -- Evaluate the same machine under a change of the index presentation.
  module Rename {w v : World Bool} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u)
                {x y} (p : res A f {t} e x ≡ y) where
    module M = Run w t x
    module N = Run v u y
    eq = tag f {t} e {x} p

    advance : ∀ n z → push (T.stage n) f e p (M.at-depth n z) ≡
                       N.at-depth n (subst State eq z)
    advance zero z = refl
    advance (suc n) z with step M.b z in h
    ... | P.halt a rewrite align-halt eq h = refl
    ... | P.tick k rewrite align-tick eq h = cong (delay ,_) (funext λ _ → advance n k)
    ... | P.send () _

    natural-run : push T.computation f e p M.closure ≡ N.closure
    natural-run = T.Equality.ext λ n →
      trans (advance n (start-state M.b)) (cong (N.at-depth n) (initial eq))

  empty = surface {X = Bool} (const false)
  program : Boundary T.computation (end false) empty
  cap (face program w) = Run.closure w (end false)
  wall (face program w) t ()
  attach (face program w) ()
  agree (face program w) t ()
  lower program f {x} p = Rename.natural-run f {end false} refl {x} p
  sides program f e p ()

  arg : Bool → Input A (end true)
  arg false = Operations.empty-tube bits-kan (λ _ → false) (λ _ → refl)
  arg true = Operations.empty-tube bits-kan (λ _ → true) (λ _ → refl)

  module Action = T.ArrowKan bits-kan Discrete.K Discrete.stable
  module Transport (b : Bool) = Action.Apply.Target program (end true) (arg b)

  reversed : ∀ b → val (Transport.a b) generic (end false) ≡ label (end {X = Bool} true) b
  reversed true = refl
  reversed false = refl

  module Carry (a : Section A) where
    module M = Run generic (end false) (val a generic (end false))
    module N = Run generic (end true) (val a generic (end true))
    module D = Discrete a
    module F = T.Along a D.K
    module Pin (n : ℕ) = Focus R {D = Model.node R ∅ void}
      (λ s → along (T.branch n s) a) (F.layer n)
    eq = D.edge generic (end false) (end true)

    move : ∀ n z (b : Tube (along (T.stage n) a) (end false) empty) →
           M.at-depth n z ≡ cap (box b generic) →
           N.at-depth n (subst State eq z) ≡ fill (F.fill-stage n b) generic (end true)
    move zero z b h = refl
    move (suc n) z b h with step M.b z in r
    ... | P.halt v rewrite align-halt eq r =
      Q.join generic (end true) _ λ j → cong (subst Value eq) (Q.at-base generic h j)
      where module Q = Pin.Pin n b done (cong fst (sym h))
    ... | P.tick k rewrite align-tick eq r =
      Q.join generic (end true) _ λ j → move n k (Q.leaf j) (Q.at-base generic h j)
      where module Q = Pin.Pin n b delay (cong fst (sym h))
    ... | P.send () _

    transported : ∀ n (b : Tube (along (T.stage n) a) (end false) empty) →
                  T.observe M.closure n ≡ cap (box b generic) →
                  fill (F.fill-stage n b) generic (end true) ≡ T.observe N.closure n
    transported n b h = trans (sym (move n (start-state M.b) b h))
                              (cong (N.at-depth n) (initial eq))

  module Stop = Run generic (end true) false
  module Loop = Run generic (end true) true

  module Computation (x : Bool) where
    open Transport x
    module D = Discrete a
    module C = Carry a
    module F = T.Along.Stable a D.K D.stable
    module InputBox = F.Diagram (evaluate program a)
    steps : ∀ n → T.observe (fill answer generic (end true)) n ≡ T.observe C.N.closure n
    steps n = C.transported n (InputBox.at-depth n) refl

  ran : ∀ n → Stop.readback n (T.observe (Transport.result false generic) n) ≡
              P.observe (P.silent-probe n) Store.F.step (Store.initial id)
  ran n = trans (cong (Stop.readback n) (Computation.steps false n))
                (Stop.agrees n (Store.initial id))

  silent : ∀ n → Loop.readback n (T.observe (Transport.result true generic) n) ≡ P.delays n
  silent n = trans (cong (Loop.readback n) (Computation.steps true n)) (loops n)
    where
      loops : ∀ m → Loop.readback m (T.observe Loop.closure m) ≡ P.delays m
      loops zero = refl
      loops (suc m) = cong P.delay (loops m)

  module Renamed (b : Bool) = Open bits-kan Action.returns program (end true) (arg b)

  coherent : ∀ b → Renamed.Triangle b
  coherent b = Renamed.sets b (λ _ _ → bits-set)

  no-certificate : ¬ P.Termination.Certificate (step false) tt
  no-certificate = P.Termination.self-edge (step false) refl

  no-force : ¬ ((x : Bool) → T.Trace generic (end true) x → Fib B generic (end true) x)
  no-force force = force true (Transport.result true generic)
