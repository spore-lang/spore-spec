{-# OPTIONS --safe --without-K #-}

-- Dependent protected products of probe types. A single control
-- tree is visible in all probes. Both components of every returned
-- value may be higher, and a probe sees the actual input there.
module Cartesian.ProbeArrow where

open import Foundation
open import Cartesian.Faces using (Dim; act-dim; _·_)
open import Cartesian.Uniform
open import Cartesian.Dependent using (Family; Fib; push)
open import Cartesian.Decision using (Decide)
open import Cartesian.Container using (IsSet; pair-set; module SetRules)
open import Cartesian.Bundle using (inject)
open import Cartesian.Anchored using (Joint)
open import Cartesian.ProbeTypes
open import Cartesian.ProbeFamily
open import Cartesian.Traces using (module Trees)
open import Cartesian.Leaves using (module Control)
open import Cartesian.Higher using (Iso; iso; encode; decode; compose)
open import Cartesian.Singular using (module Orders)
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules; module Derived)

private
  variable
    i j k : Level
    X Y J : Set

module Interpretation (R : Rules) (S : Signature) (commands : IsSet (Command S)) where
  open Derived R using (funext)
  open Control R S commands using (Tree; TreeOf; Leaf; discrete-tree; module Colour; module Delay)
  module T = Trees R S commands using (Program; module Map; module Silent)
  open T using (Program)

  protected : (A : Code J i) → family A j → family A j
  protected A (B , K) = (λ x → TreeOf (B x)) , λ α x y t →
    (l : Leaf (fst t)) → K α x y (snd t l)

  arrow : (A : Code J i) → family A j → Code J (i ⊔ j)
  arrow A D = pi A (protected A D)

  module Product {J i j} (A : Code J i) (D : family A j) where
    -- The parameter can itself have higher, dependent probe data.
    abstraction : (Z : Code J k) → Iso (Body Z A (protected A D)) (Hom Z (arrow A D))
    abstraction Z = adjunction Z A (protected A D)
    module Higher {k} (Z : Code J k) = Orders (abstraction Z)

    module Given (a : Value A) where
      pack : Iso (Result A (protected A D) a) (TreeOf (Result A D a))
      pack = iso
        (λ ((s , c) , h) → s , λ l → c l , λ ρ → h ρ l)
        (λ (s , f) → (s , (λ l → fst (f l))) , λ ρ l → snd (f l) ρ)
        (λ _ → refl) (λ _ → refl)

      module C = Colour (Result A D a) using (write; read; back-to-tree; back-to-program)
      representation : Iso (Result A (protected A D) a) (Program (Result A D a))
      representation = compose pack (iso C.write C.read C.back-to-tree C.back-to-program)
      module Observations = Orders representation

    call : Value (arrow A D) → (a : Value A) → Program (Result A D a)
    call g a = encode (Given.representation a) (evaluate A (protected A D) g a)

    silent : Value (arrow A D)
    silent = (λ x → Delay.tree , λ l → abort (Delay.empty l)) , λ ρ x a l → abort (Delay.empty l)

    quiet : ∀ a → call silent a ≡ T.Silent.z (Result A D a)
    quiet a = Delay.write (Result A D a)
      (λ l → abort (Delay.empty l) , λ ρ → abort (Delay.empty l))

    no-force : ∀ a → ¬ Result A D a → ¬ (Value (arrow A D) → Result A D a)
    no-force a empty extract = empty (extract silent)

    -- The tree shape is discrete. Once its equality is removed
    -- the same pair of readings is available at every leaf.
    protects : BasedFamily A D → BasedFamily A (protected A D)
    protects h α x y (s , c) u f g e = funext λ l →
      h α x y (c l) (u l) (f l) (g l) (cong (λ k → k l) (inject {A = labels} discrete-tree (cong pack e)))
      where
        K = snd D α x y
        L = snd (protected A D) α x y
        labels : Tree → Set j
        labels t = Leaf t → Joint K K
        pack : Joint L L → Σ Tree labels
        pack ((t , d) , v , w) = t , λ l → d l , v l , w l

    based : BasedFamily A D → Based (arrow A D)
    based h = based-pi R A (protected A D) (protects h)

    discrete : (∀ x → IsSet (fst D x)) → IsSet (fst (arrow A D))
    discrete small = SetRules.pi R λ x → pair-set discrete-tree (λ _ → SetRules.pi R λ _ → small x)

  module Compare {J X Y i j} (A : Code J i) (D : family A j)
                 (P : X → J) (Q : Y → J) (k : Y → X) (e : ∀ y → P (k y) ≡ Q y) where
    module Source = Product (at-code P A) (at-family P A D) using (call)
    module Target = Product (at-code Q A) (at-family Q A D) using (call)
    open Restrict A D P Q k e public using (move-value; move-result; H; send)

    move-function : Value (at-code P (arrow A D)) → Value (at-code Q (arrow A D))
    move-function (g , h) = g , λ y → subst (λ α → snd (arrow A D) α g) (e y) (h (k y))

    private
      step : ∀ g {α β} (p : α ≡ β) (h : snd (arrow A D) α g) x a l →
        send x (snd (g x) l) p a (h x a l) ≡
          subst (λ γ → snd (arrow A D) γ g) p h x (subst (λ γ → H γ x) p a) l
      step g refl h x a l = refl

    natural-call : ∀ g a → T.Map.lift (move-result a) (Source.call g a) ≡
                            Target.call (move-function g) (move-value A a)
    natural-call (g , h) (x , a) =
      trans (Control.Change.map-write R S commands (move-result (x , a))
               (fst (g x) , λ l → snd (g x) l , λ ρ → h ρ x (a ρ) l))
        (cong (Colour.write _) (cong (fst (g x) ,_) (funext λ l → cong (snd (g x) l ,_)
          (funext λ ρ → step g (e ρ) (h (k ρ)) x (a (k ρ)) l))))

  module Cubes {U} (eq : Decide U) where
    open Model R eq using (Env; at-probe; sub-probe; pull-code; module Realize; module Reindex)

    module With {X i j} (A : Code (Env X) i) (D : family A j) where
      module Domain = Realize A using (object; local-code)
      module Function = Realize (arrow A D) using (object; laws; automatic; module Term; module Problem; module Jointly)
      module Local w = Product (Domain.local-code w) (at-family (at-probe w) A D) using (call; quiet)
      module Next {w v} (f : w ⇒ v) =
        Compare A D (at-probe w) (at-probe v) (λ ρ → ρ · ren f) (sub-probe f) using (move-result; natural-call)
      open Function public using (object; laws; module Problem)

      open Display R eq A D public using (returns)

      call : ∀ w t → El object w t → (a : El Domain.object w t) → Program (Fib returns w t a)
      call w t = Local.call w

      natural-call : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u) g {a b}
                     (p : res Domain.object f {t} e a ≡ b) →
        T.Map.lift (push returns f {t} e {a} {b} p) (call w t g a) ≡ call v u (res object f {t} e g) b
      natural-call f e g {a} refl = Next.natural-call f g a

      -- May apply a filled function to any later argument,
      -- including one outside the image of the current domain.
      apply-fill : ∀ {r φ} {b : Tube object r φ} (d : Filler b) {w v}
        (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u) a →
        call v u (res object f {t} e (fill d w t)) a ≡ call v u (fill d v u) a
      apply-fill d {v = v} f {u = u} e a = cong (λ g → call v u g a) (natural d f e)

      general : BasedFamily A D → Kan object
      general h = Function.Jointly.whole (Product.based A D h)

      whole : (∀ x → IsSet (fst D x)) → Kan object
      whole s = Function.automatic (Product.discrete A D s)

      module Silent where
        module Global = Function.Term (Product.silent A D)
        open Global public using (input; aligned)
        module Run r φ where
          open Global.Run r φ
          remains : ∀ w t a → call w t (fill answer w t) a ≡ T.Silent.z (Fib returns w t a)
          remains w t a = trans (cong (λ g → call w t g a) (retained w t)) (Local.quiet w a)

    -- Rebuilding the dependent product at the substituted codes
    -- gives the very code obtained by reindexing the output.
    module Across {X Y i j} (δ : X → Dim Y) (A : Code (Env X) i) (D : family A j) where
      module Old = With A D using (call)
      D′ = at-family (λ α → α · δ) A D
      module New = With (pull-code δ A) D′ using (call)
      module Arg = Reindex δ A using (conversion)
      module Fun = Reindex δ (arrow A D) using (conversion; automatic; module Automatic; module Recompute; module WithCommon; module Jointly)
      open Fun public using (conversion; module Recompute; module WithCommon)

      rebuild : pull-code δ (arrow A D) ≡ arrow (pull-code δ A) D′
      rebuild = refl

      module Jointly (h : BasedFamily A D) = Fun.Jointly (Product.based A D h)

      module Automatic (s : ∀ x → IsSet (fst D x)) = Fun.Automatic (Product.discrete A D s)

      module AtWorld (w : World Y) where
        module Cases = Compare A D (at-probe (pull δ w)) (λ ρ → at-probe w ρ · δ) id
          (λ ρ → funext λ x → Cartesian.Faces.act-assoc ρ (env w) (δ x)) using (move-result; natural-call)

        substitute-call : ∀ t g a →
          T.Map.lift (Cases.move-result a) (Old.call (pull δ w) t g a) ≡
          New.call w t (apply conversion w {t} refl g) (apply Arg.conversion w {t} refl a)
        substitute-call t = Cases.natural-call
