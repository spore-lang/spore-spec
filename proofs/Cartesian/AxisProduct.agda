{-# OPTIONS --safe --without-K #-}

-- A whole input cube is chosen only at the probe itself. It
-- need not be the restriction of any input in the source cube.
-- Coercion of the result is used along this actual input.
module Cartesian.AxisProduct where

open import Foundation
open import Cartesian.Faces using (Dim; act-dim; _·_; var)
open import Cartesian.Uniform
open import Cartesian.Context using (Transport)
open import Cartesian.Decision using (Decide)
open import Cartesian.Container using (IsSet)
open import Cartesian.Axis using (module Display)
open import Cartesian.FrozenProbe using (module Represent)
open import Cartesian.ProbeTypes using (Code; family; pi; module Model)
open import Cartesian.ProbeFamily using (module Fibre; at-code; at-family; Result; module Restrict)
open import Cartesian.ProbeArrow using (module Interpretation)
open import Cartesian.Dependent using (Family; Fib; push)
open import Cartesian.Traces using (module Trees)
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules)

module Products (R : Rules) {U} (eq : Decide U) where
  open Display R eq using (Place; object; Move; Entry; module Readings; read; follow)
  open Model R eq using (Env; unit-at)

  module Domain {X i} (A : Code (Place X) i) where
    H = snd A

    Covered : Set i
    Covered = ∀ α t x (y : H (α , t) x) →
      Σ (Entry A x (α , t)) λ g → Readings.extract A (α , t) x g ≡ y

    -- An actual open input over the probe cube, varying in a
    -- fresh name and uniform under its subsequent substitutions.
    Input : Env X → fst A → Set i
    Input α x = ∀ (β : Env U) t → H (β · α , t) x

    focus : ∀ α t x → Input α x → H (α , t) x
    focus α t x g = subst (λ γ → H (γ , t) x) (unit-at α) (g var t)

    Through : Set i
    Through = ∀ α t x (y : H (α , t) x) → Σ (Input α x) λ g → focus α t x g ≡ y

    through : Covered → Transport (object A) → Through
    through cover tr α t x y =
      let (g , found) = cover α t x y
          (u , h) = Represent.tube-of R eq A tr (world U α) t x g
          q = id-dim t
          fixed = trans (sym (value u q)) (cong (subst (λ r → H (var · α , r) x) q) (cong (λ f → f var) h))
      in u , trans (cong (subst (λ γ → H (γ , t) x) (unit-at α)) fixed)
         (trans (along (unit-at α) (id-dim t) (g var)) found)
      where
        value : ∀ (u : Input α x) {s} (q : s ≡ t) →
          subst (λ r → H (var · α , r) x) q (u var s) ≡ u var t
        value u refl = refl
        along : ∀ {α β} (p : α ≡ β) {s} (q : s ≡ t) a →
          subst (λ γ → H (γ , t) x) p (subst (λ r → H (α , r) x) q a) ≡
          subst (λ a → H a x) (cong₂ _,_ p q) a
        along refl refl a = refl

    module Over {j} (D : family A j) where
      K = snd D

      family-at : ∀ α x → Input α x → Code (Place U) j
      family-at α x g = fst D x , λ { (β , t) z → K (β · α , t) x (g β t) z }

      ResultCoe : Set (i ⊔ lsuc j)
      ResultCoe = ∀ α x g → Transport (object (family-at α x g))

      module With (input : Through) (return-coe : ResultCoe) where
        -- Give the result operation an entire row of answers in
        -- the source cube. No extra values of B have to be chosen.
        private
          align : ∀ {α β} (p : α ≡ β) t x a z → K (α , t) x a z →
                  K (β , t) x (subst (λ γ → H (γ , t) x) p a) z
          align refl t x a z b = b

        deliver : ∀ α s t → ¬ (s ≡ t) → ∀ x y z →
          (∀ (β : Env U) (a : H (β · α , act-dim β s) x) →
              K (β · α , act-dim β s) x a z) →
          K (α , t) x y z
        deliver α s t n x y z source =
          let (g , p) = input α t x y
              b = Represent.step-to R eq (family-at α x g) (return-coe α x g) var s t n z
                    (λ β → source β (g β (act-dim β s)))
          in subst (λ a → K (α , t) x a z) p (align (unit-at α) t x (g var t) z b)

        pure : Move (pi A D)
        pure α s t n f source x y = deliver α s t n x y (f x) (λ β → source β x)

        module Runtime (S : Signature) (commands : IsSet (Command S)) where
          open Interpretation R S commands using (arrow)
          protected : Move (arrow A D)
          protected α s t n f source x y l =
            deliver α s t n x y (snd (f x) l) (λ β a → source β x a l)

      module Given (cover : Covered) (argument : Transport (object A)) (result : ResultCoe) =
        With (through cover argument) result using (pure; module Runtime)

      -- The product acts on the actual input and yields one
      -- protected program at the resulting dependent type.
      module Application (S : Signature) (commands : IsSet (Command S)) where
        open Interpretation R S commands using (arrow; module Product; module Compare)
        open Trees R S commands using (Program; module Map)

        module Local (w : World X) (t : Coord w) =
          Product (at-code (read w t) A) (at-family (read w t) A D) using (call; quiet; silent; no-force)

        module Later {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u) =
          Compare A D (read w t) (read v u) (λ ρ → ρ · ren f) (follow f {t} e)
            using (move-result; natural-call)

        returns : Family (object A) j
        Fib returns w t = Result (at-code (read w t) A) (at-family (read w t) A D)
        push returns f {t} e {x} refl = Later.move-result f {t} e x

        functions = object (arrow A D)
        call : ∀ w t → El functions w t → (x : El (object A) w t) → Program (Fib returns w t x)
        call = Local.call

        natural-call : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u) g {x y}
            (p : res (object A) f {t} e x ≡ y) →
          Map.lift (push returns f {t} e {x} {y} p) (call w t g x) ≡
          call v u (res functions f {t} e g) y
        natural-call f {t} e g {x} refl = Later.natural-call f {t} e g x

        apply-fill : ∀ {r φ} {b : Tube functions r φ} (d : Filler b)
          {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u) y →
          call v u (res functions f {t} e (fill d w t)) y ≡ call v u (fill d v u) y
        apply-fill d {v = v} f {u = u} e y = cong (λ g → call v u g y) (natural d f e)

  -- Recompute application after changing the ambient names.
  -- The active name still occurs in the domain and codomain.
  module Across {X Y i j} (σ : X → Dim Y) (A : Code (Place X) i) (D : family A j)
                (S : Signature) (commands : IsSet (Command S)) where
    open Interpretation R S commands using (arrow; module Compare)
    open Display R eq using (rename; module Base)
    module Old = Domain.Over.Application A D S commands using (call)
    A′ = at-code (rename σ) A
    D′ = at-family (rename σ) A D
    module New = Domain.Over.Application A′ D′ S commands using (call)
    module Arg = Base σ A using (conversion; at-place)
    module Fun = Base σ (arrow A D) using (conversion)
    module T = Trees R S commands using (module Map)

    rebuild : at-code (rename σ) (arrow A D) ≡ arrow A′ D′
    rebuild = refl

    module Local (w : World Y) (t : Coord w) where
      module Use = Compare A D (read (pull σ w) t) (rename σ ∘ read w t) id
        (Arg.at-place w t) using (move-result; natural-call)
      substitute-call : ∀ g x →
        T.Map.lift (Use.move-result x) (Old.call (pull σ w) t g x) ≡
        New.call w t (apply Fun.conversion w {t} refl g) (apply Arg.conversion w {t} refl x)
      substitute-call = Use.natural-call
