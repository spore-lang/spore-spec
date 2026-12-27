{-# OPTIONS --safe --without-K #-}

-- Sequencing on the actual infinite programs. A return passes
-- its value to the continuation without spending an extra tick.
-- A delay or request consumes one step. No head is inspected by
-- a pure term of the object language.
module Cartesian.Sequencing where

open import Foundation
open import Cartesian.Guarded using (cut; module Model)
open import Cartesian.Container using (IsSet)
open import Cartesian.Traces using (module Trees)
open import Cartesian.Uniform using (generic)
open import Cartesian.Faces using (end)
open import Task.Tree using (Signature; Command; Reply)
import Task.Tree as Finite
open import PathRules using (Rules; module Derived)

private
  variable
    i j k : Level
    X : Set i
    Y : Set j
    Z : Set k

module For (M : Rules) (S : Signature) (s : IsSet (Command S)) where
  open Derived M using (funext)
  open Model M S s using (done; delay; request)
  open Trees M S s using (Program; View; module T; module Map; module Silent)

  now : X → Program X
  T.observe (now x) zero = cut
  T.observe (now x) (suc n) = done , λ _ → x
  T.truncate (now x) zero = refl
  T.truncate (now x) (suc n) = refl

  tick : Program X → Program X
  T.observe (tick a) zero = cut
  T.observe (tick a) (suc n) = delay , λ _ → T.observe a n
  T.truncate (tick a) zero = refl
  T.truncate (tick a) (suc n) = cong (delay ,_) (funext λ _ → T.truncate a n)

  ask : (c : Command S) → (Reply S c → Program X) → Program X
  T.observe (ask c k) zero = cut
  T.observe (ask c k) (suc n) = request c , λ u → T.observe (k u) n
  T.truncate (ask c k) zero = refl
  T.truncate (ask c k) (suc n) = cong (request c ,_) (funext λ u → T.truncate (k u) n)

  module Next {i j} {X : Set i} {Y : Set j} (f : X → Program Y) where
    step : ∀ n → View X n → View Y n
    step zero a = cut
    step (suc n) (done , h) = T.observe (f (h tt)) (suc n)
    step (suc n) (delay , h) = delay , λ u → step n (h u)
    step (suc n) (request c , h) = request c , λ u → step n (h u)

    shorter : ∀ n a → T.drop Y n {generic} {end false} {tt} (step (suc n) a) ≡
      step n (T.drop X n a)
    shorter zero a = refl
    shorter (suc n) (done , h) = T.truncate (f (h tt)) (suc n)
    shorter (suc n) (delay , h) = cong (delay ,_) (funext λ u → shorter n (h u))
    shorter (suc n) (request c , h) = cong (request c ,_) (funext λ u → shorter n (h u))

  bind : Program X → (X → Program Y) → Program Y
  T.observe (bind a f) n = Next.step f n (T.observe a n)
  T.truncate (bind a f) n = trans (Next.shorter f n (T.observe a (suc n)))
    (cong (Next.step f n) (T.truncate a n))

  -- Each law compares the entire record with its truncation paths.
  left : ∀ x (f : X → Program Y) → bind (now x) f ≡ f x
  left {Y = Y} x f = T.Equality.ext Y λ { zero → refl ; (suc n) → refl }

  relabel : ∀ (a : Program X) (f : X → Y) → Map.lift f a ≡ bind a (now ∘ f)
  relabel {X = X} {Y = Y} a f = T.Equality.ext Y λ n → go n (T.observe a n)
    where
      go : ∀ n (u : View X n) → Map.go f n u ≡ Next.step (now ∘ f) n u
      go zero cut = refl
      go (suc n) (done , h) = cong (done ,_) (funext λ { tt → refl })
      go (suc n) (delay , h) = cong (delay ,_) (funext λ r → go n (h r))
      go (suc n) (request c , h) = cong (request c ,_) (funext λ r → go n (h r))

  right : ∀ (a : Program X) → bind a now ≡ a
  right a = trans (sym (relabel a id)) (Trees.map-unit M S s a)

  assoc : ∀ (a : Program X) (f : X → Program Y) (g : Y → Program Z) →
    bind (bind a f) g ≡ bind a (λ x → bind (f x) g)
  assoc {X = X} {Z = Z} a f g = T.Equality.ext Z λ n → go n (T.observe a n)
    where
      go : ∀ n (u : View X n) → Next.step g n (Next.step f n u) ≡ Next.step (λ x → bind (f x) g) n u
      go zero cut = refl
      go (suc n) (done , h) = refl
      go (suc n) (delay , h) = cong (delay ,_) (funext λ r → go n (h r))
      go (suc n) (request c , h) = cong (request c ,_) (funext λ r → go n (h r))

  before : ∀ (a : Program X) (f : X → Y) (g : Y → Program Z) →
    bind (Map.lift f a) g ≡ bind a (g ∘ f)
  before a f g = trans (cong (λ z → bind z g) (relabel a f))
    (trans (assoc a (now ∘ f) g) (cong (bind a) (funext λ x → left (f x) g)))

  after : ∀ (a : Program X) (f : X → Program Y) (g : Y → Z) →
    Map.lift g (bind a f) ≡ bind a (Map.lift g ∘ f)
  after a f g = trans (relabel (bind a f) g)
    (trans (assoc a f (now ∘ g)) (cong (bind a) (funext λ x → sym (relabel (f x) g))))

  -- Operational equations include responses of arbitrary type.
  paused : ∀ (a : Program X) (f : X → Program Y) → bind (tick a) f ≡ tick (bind a f)
  paused {Y = Y} a f = T.Equality.ext Y λ { zero → refl ; (suc n) → refl }
  requested : ∀ c (k : Reply S c → Program X) (f : X → Program Y) →
    bind (ask c k) f ≡ ask c (λ u → bind (k u) f)
  requested {Y = Y} c k f = T.Equality.ext Y λ { zero → refl ; (suc n) → refl }
  forever : (f : X → Program Y) → bind (Silent.z X) f ≡ Silent.z Y
  forever {X = X} {Y = Y} f = T.Equality.ext Y go
    where
      go : ∀ n → Next.step f n (Silent.view X n) ≡ Silent.view Y n
      go zero = refl
      go (suc n) = cong (delay ,_) (funext λ _ → go n)

  -- The well-founded Task interpretation embeds without new
  -- delays. This direction does not execute a program in Task.
  embed : Finite.Tree S X → Program X
  embed (Finite.done x) = now x
  embed (Finite.ask c k) = ask c (λ u → embed (k u))
  follows : ∀ (a : Finite.Tree S X) (f : X → Finite.Tree S Y) →
    bind (embed a) (embed ∘ f) ≡ embed (Finite._>>=_ a f)
  follows (Finite.done x) f = left x (embed ∘ f)
  follows (Finite.ask c k) f = trans (requested c (embed ∘ k) (embed ∘ f))
    (cong (ask c) (funext λ r → follows (k r) f))
