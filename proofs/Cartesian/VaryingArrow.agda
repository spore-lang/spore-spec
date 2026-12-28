{-# OPTIONS --safe --without-K #-}

-- Execute an operation in the varying representation. The output
-- is one program whose return type depends on the entire actual
-- section of arguments. Restriction may merge or create arguments.
module Cartesian.VaryingArrow where

open import Foundation
open import Cartesian.Faces using (Dim; act-dim)
open import Cartesian.Uniform
open import Cartesian.Dependent using (Family; Fib; push)
open import Cartesian.Container using (IsSet)
open import Cartesian.Traces using (module Trees)
open import Cartesian.ProgramSections using (module Theory)
open import Cartesian.Singular using (module Cubes)
open import Cartesian.FamilySpace using (module Space)
open import Cartesian.Varying using (module Model)
open import PathRules using (Rules)
open import Task.Tree using (Signature; Command)

module Interpretation (R : Rules) {k} (I : Set k) (ends : Bool → I) (shrink : ∀ s → ends false ≡ s)
    (Z : Set) (S : Signature) (commands : IsSet (Command S)) where
  open Model R I ends shrink Z using (Θ; Position; module LineAt; module Across)
  open Space R I ends shrink using (path)
  open Cubes R I ends shrink using (Shape; origin; contract; specialize)
  module Programs = Theory R S commands using (module Over; module Compare)
  open Trees R S commands using (Program; module Map)

  record Operation {X i j l} (A : Θ → Line X i) (B : ∀ a → Family (A a) j)
                   (F : Θ → Line X l) : Set (lsuc lzero ⊔ k ⊔ i ⊔ j ⊔ l) where
    field
      invoke : ∀ a w t → El (F a) w t → (x : El (A a) w t) → Program (Fib (B a) w t x)
      moves : ∀ a {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u) g x →
        Map.lift (push (B a) f {t} e {x} refl) (invoke a w t g x) ≡
        invoke a v u (res (F a) f {t} e g) (res (A a) f {t} e x)
  open Operation public

  module With {X i j l} (P : Position X) {A : Θ → Line X i} {B : ∀ a → Family (A a) j}
              {F : Θ → Line X l} (op : Operation A B F) where
    module Domain = LineAt P A using (object; Cell; module F)
    module Function = LineAt P F using (object; Cell)
    Args = Domain.object
    Functions = Function.object

    Row : ∀ w t → El Args w t → Shape (Names w) → Set j
    Row w t x p = Fib (B (P w t p)) w t (x p)
    module Each w t x = Programs.Over origin contract (Row w t x) using (Programs; collect; at; at-each; quiet)

    along : ∀ {a b} (p : a ≡ b) w t x → Fib (B a) w t x →
            Fib (B b) w t (subst (Domain.Cell w t) p x)
    along refl w t x y = y

    module Next {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u) (x : El Args w t) where
      ρ = specialize (ren f)
      x′ = res Args f {t} e x
      send : ∀ p → Row w t x (ρ p) → Row v u x′ p
      send p = push (B (P v u p)) f {t} e {Domain.F.move-to w t (x (ρ p))} refl ∘
               along (path (P w t (ρ p)) (P v u p)) w t (x (ρ p))
      module Compare = Programs.Compare origin contract (Row w t x) origin contract (Row v u x′) ρ send
        using (act; natural)

      private
        step : ∀ {a b} (q : a ≡ b) g z →
          let y = subst (Domain.Cell w t) q z
              k = subst (Function.Cell w t) q g
          in Map.lift (push (B b) f {t} e {y} refl ∘ along q w t z) (invoke op a w t g z)
           ≡ invoke op b v u (res (F b) f {t} e k) (res (A b) f {t} e y)
        step {a} refl = moves op a f {t} e

      point : ∀ (g : El Functions w t) p →
        Map.lift (send p) (invoke op (P w t (ρ p)) w t (g (ρ p)) (x (ρ p))) ≡
        invoke op (P v u p) v u (res Functions f {t} e g p) (x′ p)
      point g p = step (path (P w t (ρ p)) (P v u p)) (g (ρ p)) (x (ρ p))

    returns : Family Args (k ⊔ j)
    Fib returns w t x = ∀ p → Row w t x p
    push returns f {t} e {x} refl = Next.Compare.act f {t} e x

    answers : ∀ w t → El Functions w t → (x : El Args w t) → Each.Programs w t x
    answers w t g x p = invoke op (P w t p) w t (g p) (x p)

    call : ∀ w t → El Functions w t → (x : El Args w t) → Program (Fib returns w t x)
    call w t g x = Each.collect w t x (answers w t g x)

    pointwise : ∀ w t g x p → Map.lift (Each.at w t x p) (call w t g x) ≡ answers w t g x p
    pointwise w t g x = Each.at-each w t x (answers w t g x)

    natural-call : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u)
      g {x y} (p : res Args f {t} e x ≡ y) →
      Map.lift (push returns f {t} e {x} {y} p) (call w t g x) ≡ call v u (res Functions f {t} e g) y
    natural-call {w} {v} f {t} {u} e g {x} refl = Next.Compare.natural f {t} e x
      (answers w t g x) (answers v u (res Functions f {t} e g) (res Args f {t} e x))
      (Next.point f {t} e x g)

    apply-fill : ∀ {r φ} {b : Tube Functions r φ} (d : Filler b)
      {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u) y →
      call v u (res Functions f {t} e (fill d w t)) y ≡ call v u (fill d v u) y
    apply-fill d {v = v} f {u = u} e y = cong (λ g → call v u g y) (natural d f e)

  -- A change of names may simultaneously change both actions,
  -- both representations and the family of returned values.
  record Comparison {X Y i j l i′ j′ l′}
      {A : Θ → Line X i} {B : ∀ a → Family (A a) j} {F : Θ → Line X l}
      {A′ : Θ → Line Y i′} {B′ : ∀ a → Family (A′ a) j′} {F′ : Θ → Line Y l′}
      (δ : X → Dim Y) (op : Operation A B F) (op′ : Operation A′ B′ F′)
      : Set (lsuc (k ⊔ i ⊔ j ⊔ l ⊔ i′ ⊔ j′ ⊔ l′)) where
    field
      args : ∀ a → Change (sub δ) (A a) (A′ a)
      functions : ∀ a → Change (sub δ) (F a) (F′ a)
      result : ∀ a w t x → Fib (B a) (pull δ w) t x → Fib (B′ a) w t (apply (args a) w {t} refl x)
      agrees : ∀ a w t g x →
        Map.lift (result a w t x) (invoke op a (pull δ w) t g x) ≡
        invoke op′ a w t (apply (functions a) w {t} refl g) (apply (args a) w {t} refl x)
  open Comparison public

  module ChangeOf {X Y i j l i′ j′ l′}
      {A : Θ → Line X i} {B : ∀ a → Family (A a) j} {F : Θ → Line X l}
      {A′ : Θ → Line Y i′} {B′ : ∀ a → Family (A′ a) j′} {F′ : Θ → Line Y l′}
      (P : Position X) (Q : Position Y) {δ : X → Dim Y}
      {op : Operation A B F} {op′ : Operation A′ B′ F′} (m : Comparison δ op op′) where
    module Old = With P op using (module Domain; module Function; Row; along; call; answers)
    module New = With Q op′ using (Row; call; answers)
    module D = Across P Q A A′ δ (args m) using (conversion)
    module H = Across P Q F F′ δ (functions m) using (conversion)

    module AtWorld (w : World Y) (t : Coord w) where
      v = pull δ w
      change-arg = apply D.conversion w {t} refl
      change-fn = apply H.conversion w {t} refl

      private
        step : ∀ {a b} (q : a ≡ b) g x →
          let z = subst (Old.Domain.Cell v t) q x
              f = subst (Old.Function.Cell v t) q g
          in Map.lift (result m b w t z ∘ Old.along q v t x) (invoke op a v t g x)
           ≡ invoke op′ b w t (apply (functions m b) w {t} refl f) (apply (args m b) w {t} refl z)
        step {a} refl = agrees m a w t

      send : ∀ x p → Old.Row v t x p → New.Row w t (change-arg x) p
      send x p = result m (Q w t p) w t (Old.Domain.F.move-to v t (x p)) ∘
                 Old.along (path (P v t p) (Q w t p)) v t (x p)

      module Compare x = Programs.Compare origin contract (Old.Row v t x)
                           origin contract (New.Row w t (change-arg x)) id (send x) using (act; natural)

      substitute-call : ∀ g x → Map.lift (Compare.act x) (Old.call v t g x) ≡
                         New.call w t (change-fn g) (change-arg x)
      substitute-call g x = Compare.natural x (Old.answers v t g x)
        (New.answers w t (change-fn g) (change-arg x))
        (λ p → step (path (P v t p) (Q w t p)) (g p) (x p))
