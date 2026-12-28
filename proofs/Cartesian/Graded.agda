{-# OPTIONS --safe --without-K #-}

-- A static purity parameter selects an interpretation, never a
-- first-class value. Reuse the join and order of Purity.Lattice.
-- The execution equation of dependent sequencing covers all four
-- grade combinations, with the exact pure case kept pure.
module Cartesian.Graded where

open import Foundation
open import Purity.Lattice using (Purity; pure; runtime; _≤_; pure-bot; runtime-top; _∨_; ≤-trans)
open import Cartesian.Container using (IsSet)
open import Cartesian.Paired
import Cartesian.Pointed as T
import Cartesian.ProtectedTerms as Bodies
import Cartesian.Sequencing as Seq
open import Cartesian.Traces using (module Trees)
open import Cartesian.OpenProducts using (evaluate)
open import Cartesian.Higher using (Iso; encode; decode)
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules)

private
  variable
    J : Set
    h i j : Level
    p q r′ : Purity

module For (M : Rules) (S : Signature) (s : IsSet (Command S)) where
  module E = Effect M S s using (hidden)
  module B = Bodies.Effect M S s using (unit; module Over; module AtEnv)
  grade : Purity → (Γ : Pair J h) → FamilyAt Γ i → FamilyAt Γ i
  grade pure Γ A = A
  grade runtime Γ A = E.hidden Γ A
  Body : Purity → (Γ : Pair J h) → FamilyAt Γ i → Set (h ⊔ i)
  Body p Γ A = Section Γ (grade p Γ A)
  arrow : Purity → (A : Pair J i) → FamilyAt A j → Pair J (i ⊔ j)
  arrow p A D = Π A (grade p A D)

  -- The action of a runtime call cannot be projected out of
  -- this judgment. Pure bodies have the ordinary value judgment.
  module Over {J h i} (Γ : Pair J h) (A : FamilyAt Γ i) where
    up : p ≤ q → Body p Γ A → Body q Γ A
    up runtime-top a = a
    up {q = q} pure-bot a with q
    ... | pure = a
    ... | runtime = section (B.unit (left Γ) (L A) (l a))
      (B.unit (right Γ) (R A) (r a)) (λ _ _ _ → T.star)

    coherent : (e : p ≤ q) (d : q ≤ r′) (a : Body p Γ A) → up d (up e a) ≡ up (≤-trans e d) a
    coherent pure-bot pure-bot a = refl
    coherent pure-bot runtime-top a = refl
    coherent runtime-top e a = refl

    raise : (p : Purity) → Body p Γ A → Body runtime Γ A
    raise pure = up pure-bot
    raise runtime = id

    module With {j} (D : FamilyAt (extend Γ A) j) where
      module F p = Products Γ A (grade p (extend Γ A) D) using (functions; abstracts)
      Arrow : Purity → FamilyAt Γ (i ⊔ j)
      Arrow = F.functions
      abstracts : ∀ p → Iso (Body p (extend Γ A) D) (Section Γ (Arrow p))
      abstracts = F.abstracts

  module Chain {J h i j} (Γ : Pair J h) (A : FamilyAt Γ i) (D₀ : FamilyAt (extend Γ A) j) where
    open Over.With Γ A D₀ using (Arrow; abstracts)
    module Dom = Over Γ A using (raise)
    module Cod = Over (extend Γ A) D₀ using (raise; up)

    -- The purity of calling a closure, independent of the purity
    -- of evaluating the expression which constructed it.
    widen : p ≤ q → Section Γ (Arrow p) → Section Γ (Arrow q)
    widen {p} {q} e f = encode (abstracts q) (Cod.up e (decode (abstracts p) f))
    runtime-arrow : (p : Purity) → Section Γ (Arrow p) → Section Γ (Arrow runtime)
    runtime-arrow p f = encode (abstracts runtime) (Cod.raise p (decode (abstracts p) f))

    module F = B.Over.Dependent (left Γ) (L A) (L D₀) using (result; save; accepts-pure)
    module G = B.Over.Dependent (right Γ) (R A) (R D₀) using (result; save; accepts-pure)
    result : FamilyAt Γ (i ⊔ j)
    result = family F.result G.result λ x y p z w →
      Σ (D A x y p (fst z) (fst w)) λ v → D D₀ (x , fst z) (y , fst w) (p , v) (snd z) (snd w)

    promotion : ∀ f → l (widen {q = runtime} pure-bot f) ≡ F.accepts-pure (l f)
    promotion f = refl

    direct : Section Γ A → Section Γ (Arrow pure) → Section Γ result
    l (direct a f) = (λ z → fst (l a) z , fst (l f) z (fst (l a) z)) ,
      λ α z u → snd (l a) α z u , snd (l f) α z u (fst (l a) z) (snd (l a) α z u)
    r (direct a f) = (λ z → fst (r a) z , fst (r f) z (fst (r a) z)) ,
      λ α z u → snd (r a) α z u , snd (r f) α z u (fst (r a) z) (snd (r a) α z u)
    preserves (direct a f) x y p = preserves a x y p , preserves f x y p _ _ (preserves a x y p)

    protected : (p q : Purity) → Body p Γ A → Section Γ (Arrow q) → Body runtime Γ result
    protected p q a k = section (F.save (l arg) (l f)) (G.save (r arg) (r f)) (λ _ _ _ → T.star)
      where
        arg = Dom.raise p a
        f = runtime-arrow q k

    sequence : (p q : Purity) → Body p Γ A → Section Γ (Arrow q) → Body (p ∨ q) Γ result
    sequence pure pure = direct
    sequence pure runtime = protected pure runtime
    sequence runtime q = protected runtime q

    module Done = Over Γ result using (raise)

    -- Each side of a related judgment is observable only in
    -- the external machine semantics. It suffices to state the
    -- execution theorem for an arbitrary first run.
    module AtEnv (γ : T.El (left Γ)) where
      module X = B.AtEnv (left Γ) (L A) γ using (run; Result; unit-law)
      module Y = B.AtEnv (left Γ) F.result γ using (run; Result; unit-law)
      module Z = B.Over.Dependent.Run (left Γ) (L A) (L D₀) γ using (sequence; join; module Function; executes)
      open Seq.For M S s using (now; bind) renaming (left to immediate)
      open Trees M S s using (module Map) renaming (module T to Trace)

      private
        pure-law : ∀ a f → Y.run (l (Done.raise pure (direct a f))) ≡
          Y.run (l (protected pure pure a f))
        pure-law a f = trans (Y.unit-law (l (direct a f))) (sym steps)
          where
            x = evaluate (left Γ) (L A) (l a) γ
            k = F.accepts-pure (l f)
            g = λ v → Map.lift (Z.join v) (Z.Function.call k v)
            steps : Y.run (l (protected pure pure a f)) ≡ now (evaluate (left Γ) F.result (l (direct a f)) γ)
            steps = trans (Z.sequence (l (Dom.raise pure a)) k)
              (trans (cong (λ t → bind t g) (X.unit-law (l a))) (trans (immediate x g)
                (trans (cong (Map.lift (Z.join x)) (Z.executes (l f) x))
                  (Trace.Equality.ext _ λ { zero → refl ; (suc n) → refl }))))

        raises : ∀ p q a f → Y.run (l (Done.raise (p ∨ q) (sequence p q a f))) ≡
          Y.run (l (protected p q a f))
        raises pure pure = pure-law
        raises pure runtime a f = refl
        raises runtime q a f = refl

      computes : ∀ p q a f → Y.run (l (Done.raise (p ∨ q) (sequence p q a f))) ≡
        bind (X.run (l (Dom.raise p a)))
          (λ x → Map.lift (Z.join x) (Z.Function.call (l (runtime-arrow q f)) x))
      computes p q a f = trans (raises p q a f)
        (Z.sequence (l (Dom.raise p a)) (l (runtime-arrow q f)))

  module ChangeOf {J K h k} (δ : K → J) (Γ : Pair J h) (Δ : Pair K k)
      (σ : Value (Π Δ (constant Δ (pull δ Γ)))) where
    module Input {i} (A : FamilyAt Γ i) where
      open Change δ Γ Δ σ A public using (reindex; under)
      body : ∀ p → Body p Γ A → Body p Δ reindex
      body pure = Change.change δ Γ Δ σ A
      body runtime = Change.change δ Γ Δ σ (E.hidden Γ A)
      promoted : ∀ p a → body runtime (Over.raise Γ A p a) ≡ Over.raise Δ reindex p (body p a)
      promoted pure a = refl
      promoted runtime a = refl

    module With {i j} (A : FamilyAt Γ i) (D₀ : FamilyAt (extend Γ A) j) where
      open Input A using (reindex; under)
      D′ = Change.reindex δ (extend Γ A) (extend Δ reindex) under D₀
      module Old = Over.With Γ A D₀ using (Arrow)
      module New = Over.With Δ reindex D′ using (Arrow)
      function : ∀ p q → Body p Γ (Old.Arrow q) → Body p Δ (New.Arrow q)
      function p pure = Input.body (Old.Arrow pure) p
      function p runtime = Input.body (Old.Arrow runtime) p
