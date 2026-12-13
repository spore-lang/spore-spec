{-# OPTIONS --safe --without-K #-}

module IdentityLaws where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Core
import Builtin
import Cubical
import Bridges

-- These equations check library definitions on open arguments. The
-- reflexivity cases of Id.inductor and transport are also checked from
-- builtin-mltt.sp and identity-path-bridges.sp.
module First where
  open Builtin

  double-reverse : ∀ {u} {A : Set u} {a b : A} (p : s-Id A a b) →
    s-Id (s-Id A a b) (s-symm (s-symm p)) p
  double-reverse {A = A} {a} p =
    s-Id·inductor (λ {x} q → s-Id (s-Id A a x) (s-symm (s-symm q)) q)
      (s-Id·refl (s-Id·refl a)) p

  right-unit : ∀ {u} {A : Set u} {a b : A} (p : s-Id A a b) →
    s-compose p (s-Id·refl b) ≡ p
  right-unit p = refl

  congr-identity : ∀ {u} {A : Set u} {a b : A} (p : s-Id A a b) →
    s-Id (s-Id A a b) (s-congr-arg (λ x → x) p) p
  congr-identity {A = A} {a} p =
    s-Id·inductor (λ {x} q → s-Id (s-Id A a x) (s-congr-arg (λ y → y) q) q)
      (s-Id·refl (s-Id·refl a)) p

module Second (paths : Paths) where
  open Cubical paths
  open Bridges paths

  -- The client must prove both inverse laws for arbitrary witnesses.
  from-id : ∀ {u} {A : Set u} {a b : A} (p : s-Id A a b) →
    s-Path (s-Id A a b) (s-path-to-id (s-id-to-path p)) p
  from-id = s-id-roundtrip

  from-path : ∀ {u} {A : Set u} {a b : A} (p : s-Path A a b) →
    s-Path (s-Path A a b) (s-id-to-path (s-path-to-id p)) p
  from-path = s-path-roundtrip

  reverse : ∀ {u} {A : Set u} {a b : A} (p : s-Path A a b) →
    s-path-symm p ≡ s-path-transport (λ x → s-Path A x a) p (s-Path·refl a)
  reverse p = refl

  compose : ∀ {u} {A : Set u} {a b c : A} (p : s-Path A a b) (q : s-Path A b c) →
    s-path-compose p q ≡ s-path-transport (λ x → s-Path A a x) q p
  compose p q = refl

  -- An explicit witness is required here, even with a constant second path.
  right-unit : ∀ {u} {A : Set u} {a b : A} (p : s-Path A a b) →
    s-Path (s-Path A a b) (s-path-compose p (s-Path·refl b)) p
  right-unit {A = A} {a} p = s-path-transport-refl (λ x → s-Path A a x) p

  funext : Identity.Funext second
  funext = s-funext
