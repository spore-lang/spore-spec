{-# OPTIONS --safe --without-K #-}

-- A program returning a section over a contractible space, or
-- a section of programs. The conversions preserve the entire
-- trace, not only terminating leaves or each finite prefix.
module Cartesian.ProgramSections where

open import Foundation
open import Cartesian.Higher using (Iso; iso)
open import Cartesian.Container using (IsSet)
open import Cartesian.Singular using (module Orders)
open import Cartesian.Traces using (module Trees)
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules; module Derived)

private
  variable
    i j k l : Level

module Theory (R : Rules) (S : Signature) (commands : IsSet (Command S)) where
  open Derived R using (funext)
  open Trees R S commands using (Program; module Map; map-unit; map-compose; module Silent; silent-map)

  module Over {k i} {P : Set k} (o : P) (contract : ∀ p → o ≡ p) (F : P → Set i) where
    Values = ∀ p → F p
    Programs = ∀ p → Program (F p)
    at : ∀ p → Values → F p
    at p f = f p

    extend : F o → Values
    extend x p = subst F (contract p) x

    read : Program Values → Programs
    read z p = Map.lift (at p) z

    collect : Programs → Program Values
    collect g = Map.lift extend (g o)

    private
      along : ∀ (g : Programs) {p} (e : o ≡ p) → Map.lift (subst F e) (g o) ≡ g p
      along g refl = map-unit (g o)

      extend-id : extend ∘ at o ≡ id
      extend-id = funext λ g → funext λ p → transport g (contract p)
        where
          transport : ∀ (g : Values) {p} (e : o ≡ p) → subst F e (g o) ≡ g p
          transport g refl = refl

    at-each : ∀ g p → read (collect g) p ≡ g p
    at-each g p = trans (map-compose extend (at p) (g o)) (along g (contract p))

    original : ∀ z → collect (read z) ≡ z
    original z = trans (map-compose (at o) extend z)
      (trans (cong (λ f → Map.lift f z) extend-id) (map-unit z))

    representation : Iso (Program Values) Programs
    representation = iso read collect original (λ g → funext (at-each g))
    module Higher = Orders representation

    quiet : ∀ g → (∀ p → g p ≡ Silent.z (F p)) → collect g ≡ Silent.z Values
    quiet g h = trans (cong (Map.lift extend) (h o)) (silent-map extend)

  module Compare {k l i j} {P : Set k} {Q : Set l}
                 (o : P) (contract : ∀ p → o ≡ p) (F : P → Set i)
                 (s : Q) (shrink : ∀ q → s ≡ q) (G : Q → Set j)
                 (ρ : Q → P) (f : ∀ q → F (ρ q) → G q) where
    module L = Over o contract F
    module N = Over s shrink G
    act : L.Values → N.Values
    act g q = f q (g (ρ q))

    natural : ∀ g h → (∀ q → Map.lift (f q) (g (ρ q)) ≡ h q) →
              Map.lift act (L.collect g) ≡ N.collect h
    natural g h e = trans (sym (N.original _)) (cong N.collect (funext point))
      where
        z = L.collect g
        point : ∀ q → N.read (Map.lift act z) q ≡ h q
        point q = trans (map-compose act (N.at q) z)
          (trans (sym (map-compose (L.at (ρ q)) (f q) z))
                 (trans (cong (Map.lift (f q)) (L.at-each g (ρ q))) (e q)))
