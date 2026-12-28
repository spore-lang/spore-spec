{-# OPTIONS --safe --without-K #-}

-- Each endpoint fixes the identity of the shared type. A probe
-- keeping a variable may still see a full predicate on this type.
module Cartesian.Marked where

open import Foundation
open import Cartesian.Faces using (Dim; var; end; _·_; act-dim)
open import Cartesian.Uniform
open import Cartesian.Anchored using (pointed; Joint)
open import Cartesian.ProbeTypes using (family; BasedFamily)
open import Cartesian.ArrowTest using (module FamilyTest)
open import Cartesian.Palette using (module Example)
open import Cartesian.Corners using (domain; eq; Allowed; Closed; Env)
open import PathRules using (Rules)

Mark : Dim ⊤ → Set → Set₁
Mark (end _) Y = Y ≡ Bool
Mark (var _) Y = Y → Set

Extra : Bool → Set₁
Extra false = Set
Extra true = Bool → Set

data-at : Set → family domain (lsuc lzero)
data-at T = (λ _ → Set) , λ α x _ Y → Mark (α false) Y × Extra x × T

module Proof (R : Rules) (T : Set) where
  module Family = FamilyTest R eq domain (data-at T) using (Local; Marks; pure)
  open Family using (Marks)

  private
    to-zero : (w : World Bool) → Names w → Dim ⊤
    to-zero w _ = end false
    closed : ∀ w x → Allowed (to-zero w · env w) x
    closed w false = tt
    closed w true a = at (env w a)
      where
        at : ∀ d → Closed (act-dim (to-zero w) d)
        at (var _) = tt
        at (end _) = tt

    anchor : ∀ w x Y → Marks w x Y → Y ≡ Bool
    anchor w x Y h = read (env w false) (fst (h (to-zero w) (closed w x)))
      where
        read : ∀ d → Mark (act-dim (to-zero w) d) Y → Y ≡ Bool
        read (var _) p = p
        read (end _) p = p

  local : Family.Local
  local w x = pointed Bool (anchor w x)

  -- The same argument cannot be run at an isolated open probe.
  module Open (t : T) (p : Bool ≡ Bool) (flips : cast p true ≡ false) where
    open Example R p flips using (predicate; disjoint)

    private
      q : Env
      q _ = var tt
      H : Set → Set₁
      H Y = snd (data-at T) q false tt Y
      mark : ∀ Y → ⊤ ⊎ Y → H Y
      mark Y u = predicate Y u , Bool , t
      change : ∀ {X Y : Set} (e : X ≡ Y) x →
        _≡_ {A = Joint H H} (X , mark X (inl tt) , mark X (inr x))
                            (Y , mark Y (inl tt) , mark Y (inr (cast e x)))
      change refl x = refl

    not-each : ¬ BasedFamily domain (data-at T)
    not-each h = disjoint (sym (cong fst
      (h q false tt Bool (mark Bool (inl tt)) (mark Bool (inr true)) (mark Bool (inr false))
        (trans (change p true) (cong (λ x → Bool , mark Bool (inl tt) , mark Bool (inr x)) flips)))))
