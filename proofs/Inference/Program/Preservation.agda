{-# OPTIONS --safe --without-K #-}

-- Contracting a forwarding lambda can reveal a tracked local. Pattern
-- telescopes can therefore have different origins on the two sides.
-- Preserve types, order and coverage without assuming equal origins.
open import Foundation
open import Data.Dickson using (Fin)
open import Inference.Program.Syntax
open import Inference.Program.Flow using (Table)
import Inference.Program.Forwarding as F

module Inference.Program.Preservation {m : ℕ} (D : Language.Program (Fin m)) (direct : Table m)
    (π : F.Action D) (ok : F.Image.Implements D π) where

open Language (Fin m)
open import Inference.Program.Typing D direct
open import Inference.Program.Patterns
open Scope {Fin m}
open F D using (choose; contract; keep; forward)
open F.Image D π

private
  variable
    a b : Ty
    Γ Δ Θ Ξ : Context
    s : Owner
    i d : ℕ
    g h : Origin
    p : Pattern
    t : Term
    bs : Rows
    gs : Tests

data Same : Context → Context → Set where
  initial : Same [] []
  slot : Same Γ Δ → Same ((a , g) ∷ Γ) ((a , h) ∷ Δ)

private
  unchanged : ∀ Γ → Same Γ Γ
  unchanged [] = initial
  unchanged (_ ∷ Γ) = slot (unchanged Γ)

  extend : Same Γ Δ → Same Θ Ξ → Same (Γ ++ Θ) (Δ ++ Ξ)
  extend initial q = q
  extend (slot p) q = slot (extend p q)

  refer : Same Γ Δ → at i Γ ≡ hit (a , g) → Has miss Δ (var i) a
  refer {i = zero} initial ()
  refer {i = suc i} initial ()
  refer {i = zero} (slot _) refl = local refl
  refer {i = suc i} (slot r) p with refer {i = i} r p
  ... | local q = local q

  refit : ∀ {l} → Fits d a g p Γ l → ∀ h → Σ Context λ Δ → Fits d a h p Δ l × Same Γ Δ
  refit (annotation p) h with refit p h
  ... | _ , q , r = _ , annotation q , r
  refit ignore _ = _ , ignore , initial
  refit capture _ = _ , capture , slot initial
  refit numeral _ = _ , numeral , initial
  refit truth _ = _ , truth , initial
  refit (pair {o = o} s l r) h with refit l (take-field o h) | refit r (leave-fields o h)
  ... | _ , u , p | _ , v , q = _ , pair s u v , extend p q
  refit (in-left p) h with refit p (project h first-slot)
  ... | _ , q , r = _ , in-left q , r
  refit (in-right p) h with refit p (project h first-slot)
  ... | _ , q , r = _ , in-right q , r
  refit (leaf p) h with refit p (project h first-slot)
  ... | _ , q , r = _ , leaf q , r
  refit (fork p) h with refit p (project h first-slot)
  ... | _ , q , r = _ , fork q , r
  refit stop _ = _ , stop , initial
  refit (cons {o = o} s l r) h with refit l (take-field o h) | refit r (leave-fields o h)
  ... | _ , u , p | _ , v , q = _ , cons s u v , extend p q

  -- The calling expression may use any verified declaration. Actual
  -- recursive bodies are checked under their own owner, below.
  mutual
    transport : Same Γ Δ → Has s Γ t a → Has miss Δ (term t) a
    transport r (local {i = i} p) = refer {i = i} r p
    transport r num = num
    transport r bit′ = bit′
    transport r single = single
    transport r empty-list = empty-list
    transport r (tuple′ x y) = tuple′ (transport r x) (transport r y)
    transport r (item′ x y) = item′ (transport r x) (transport r y)
    transport r (left′ x) = left′ (transport r x)
    transport r (right′ x) = right′ (transport r x)
    transport r (leaf′ x) = leaf′ (transport r x)
    transport r (fork′ x) = fork′ (transport r x)
    transport r (abstract′ {t = t} k) with choose (contract π) t
    ... | keep = abstract′ (transport (slot r) k)
    ... | forward i = refer {i = i} r (snd (captured k))
    transport r (apply′ x y) = apply′ (transport r x) (transport r y)
    transport r (bind′ x y) = bind′ (transport r x) (transport (slot r) y)
    transport {Δ = Δ} r (acquire {f = f} {a = a} {as} shape _) =
      subst (λ d → Has miss Δ (entry (to f)) (a ⇒ arrows as (result d))) (ok f)
        (acquire (trans (cong domains (ok f)) shape) tt)
    transport {Δ = Δ} r (invoke′ {f = f} {xs = xs} h _) =
      subst (λ d → Has miss Δ (invoke (to f) (terms xs)) (result d)) (ok f)
        (invoke′ (subst (λ d → Arguments miss Δ (terms xs) (domains d))
          (sym (ok f)) (actuals r h)) tt)
    transport {Δ = Δ} r (match′ {x = x} u k cover) =
      match′ (transport r u) (branches r (origin Δ (term x)) k) cover

    actuals : ∀ {xs as} → Same Γ Δ → Arguments s Γ xs as → Arguments miss Δ (terms xs) as
    actuals r none′ = none′
    actuals r (arg′ h k) = arg′ (transport r h) (actuals r k)

    branches : ∀ {ms} → Same Γ Δ → ∀ h → Branches s Γ a g b d bs ms →
      Branches miss Δ a h b d (rows bs) ms
    branches r h finish = finish
    branches r h (plain p x k) with refit p h
    ... | _ , q , e = plain q (transport (extend e r) x) (branches r h k)
    branches r h (guarded p x k) with refit p h
    ... | _ , q , e = guarded q (conditions (extend e r) x) (branches r h k)

    conditions : Same Γ Δ → Conditions s Γ gs t b → Conditions miss Δ (tests gs) (term t) b
    conditions r (body′ k) = body′ (transport r k)
    conditions {Δ = Δ} r (test′ {x = x} u p k) with refit p (origin Δ (term x))
    ... | _ , q , e = test′ (transport r u) q (conditions (extend e r) k)

-- For an external expression only, changing provenance preserves the
-- judgment. No license for a recursive call crosses this boundary.
relabel : Same Γ Δ → Has miss Γ t a → Has miss Δ (term t) a
relabel = transport

typed : Has miss Γ t a → Has miss Γ (term t) a
typed {Γ} = relabel (unchanged Γ)

-- Use the image's actual checked edge licences for calls in a body.
-- Copying them from the old owner would not be justified by typing.
typed-body : Definitions → ∀ f → let d = D f in
  Has (hit (to f)) (parameters id (domains d) []) (term (code d)) (result d)
typed-body defs f =
  subst (λ d → Has (hit (to f)) (parameters id (domains d) []) (code d) (result d))
    (ok f) (defs (to f))
