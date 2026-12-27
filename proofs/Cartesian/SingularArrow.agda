{-# OPTIONS --safe --without-K #-}

-- Transport an actual representation, including its beta and
-- separation laws, along a natural equivalence of result families.
module Cartesian.SingularArrow where

open import Foundation
open import Cartesian.Faces using (act-dim; Dim)
open import Cartesian.Uniform hiding (back)
open import Cartesian.Dependent using (Family; Fib; push)
open import Cartesian.Context
open import Cartesian.Kripke using (Product; Operation; op; run; runs; module Assemble)
open import Cartesian.Higher using (Iso; iso; encode; decode; back; forth)
open import Cartesian.Container using (IsSet)
open import Cartesian.RuntimeArrow using (module Runtime; module TraceLaws)
open import Cartesian.Exponential using (module Guard; module Transform; module Substitution)
open import Cartesian.Singular using (power; module Cubes; module Orders; module Lift; module Stable;
                                      module ChangeProbe)
open import PathRules using (Rules)
open import Task.Tree using (Signature; Command)

module Transfer {X i j l} {A : Line X i} (B : Family A j) (C : Family A l)
                (E : ∀ w t x → Iso (Fib B w t x) (Fib C w t x))
                (square : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u)
                            {x y} (p : res A f e x ≡ y) z →
                    push C f e p (encode (E w t x) z) ≡ encode (E v u y) (push B f e p z)) where
  private
    cancel : ∀ {w t x} {a b} → encode (E w t x) a ≡ encode (E w t x) b → a ≡ b
    cancel {w} {t} {x} {a} {b} h =
      let d = E w t x in trans (sym (back d a)) (trans (cong (decode d) h) (back d b))

    lower : Operation C → Operation B
    run (lower g) w t x = decode (E w t x) (run g w t x)
    runs (lower g) {w} {v} f {t} {u} e {x} {y} p = cancel {v} {u} {y}
      (trans (sym (square f e p _))
        (trans (cong (push C f e p) (forth (E w t x) (run g w t x)))
          (trans (runs g f e p) (sym (forth (E v u y) (run g v u y))))))

  product : ∀ {k} → Product B k → Product C k
  Product.obj (product P) = Product.obj P
  Product.laws (product P) = Product.laws P
  Product.call (product P) w t a x = encode (E w t x) (Product.call P w t a x)
  Product.commutes (product P) {w} {v} f {t} {u} e a {x} {y} p =
    trans (square f e p _) (cong (encode (E v u y)) (Product.commutes P f e a p))
  Product.abstract-op (product P) g = Product.abstract-op P (lower g)
  Product.beta (product P) g {w} {v} f {t} {u} e x =
    trans (cong (encode (E v u x)) (Product.beta P (lower g) f e x))
          (forth (E v u x) (run g v u x))
  Product.separate (product P) h =
    Product.separate P λ {v} f {u} e x → cancel {v} {u} {x} (h f e x)

  -- Keep the underlying object, transport its abstraction and
  -- application. Filling agrees for any pair of matched boxes.
  module Represented (D : Transport A) (K : Over.Filling D B) (H : Over.Filling D C)
                     (α : Compare.Action D D stay B C)
                     (acts : ∀ a t x → α a {t} refl x ≡ encode (E (cube a) t (travel D a t)) x)
                     (preserved : Compare.Preserved D D stay α K H)
                     {k} (old : Product B k) where
    open Compare D D stay
    module O = Over D
    module U₀ = Product old
    new = product old
    module V₀ = Product new
    module First = Assemble old (O.Solve.solution K)
    module Second = Assemble new (O.Solve.solution H)

    whole : Kan U₀.obj
    whole = Second.kan

    unchanged : Change fixed U₀.obj U₀.obj
    apply unchanged _ refl f = f

    module Pair {r φ} {b c : Tube U₀.obj r φ} (m : Matches unchanged b c) where
      module L = O.Solve K (U₀.boundary b)
      module N = O.Solve H (V₀.boundary c)

      related : Match α L.evaluated N.evaluated
      include related _ _ = tt
      bottom related a h = trans (acts a (start r (cube a)) _)
        (cong (λ g → V₀.call (cube a) _ g (travel D a _)) (caps m (cube a)))
      side related a h {t} refl p q = trans (acts a t _)
        (cong (λ g → V₀.call (cube a) t g (travel D a t)) (walls m (cube a) refl p q))

      result : ∀ w t x → encode (E w t x) (run (op L.solution) w t x) ≡ run (op N.solution) w t x
      result w t x = align (returns D a) (O.answer K L.evaluated a tt t) (O.answer H N.evaluated a tt t)
        (trans (sym (acts a t _)) (preserved related a tt {t} refl))
        where
          a = point w t x
          align : ∀ {y z} (q : y ≡ z) (b : Fib B w t y) (c : Fib C w t y) →
                  encode (E w t y) b ≡ c →
                  encode (E w t z) (subst (Fib B w t) q b) ≡ subst (Fib C w t) q c
          align refl b c h = h

    compare : Preserves unchanged First.kan whole
    compare {b = b} {c} m w {t} refl = V₀.separate {w} {t}
      {fill (First.kan b) w t} {fill (whole c) w t} λ {v} f {u} e x →
        trans (cong (encode (E v u x)) (U₀.beta (op (First.Given.d b)) f e x))
          (trans (Pair.result m v u x) (sym (V₀.beta (op (Second.Given.d c)) f e x)))

module Probes (R : Rules) (S : Signature) (commands : IsSet (Command S))
              {X i j k} {A : Line X i} (B : Family A j)
              (I : Set k) (ends : Bool → I) (shrink : ∀ s → ends false ≡ s) (V : Set) where
  module C = Cubes R I ends shrink using (Shape; origin; represent; specialize)
  P = C.Shape V
  H = power P B
  module T = Runtime R S commands B using (Trace; computation)
  module T′ = Runtime R S commands H using (Trace; computation)
  module L = TraceLaws R S commands B H using (module M; module Round; module Pre; module Post)
  module M = TraceLaws R S commands H B using (module M; module Round; module Pre; module Post)

  write : ∀ w t x → T.Trace w t x → T′.Trace w t x
  write w t x = L.M.lift {w} {t} {x} {w} {t} {x} (λ z _ → z)

  read : ∀ w t x → T′.Trace w t x → T.Trace w t x
  read w t x = M.M.lift {w} {t} {x} {w} {t} {x} (λ z → z C.origin)

  trace : ∀ w t x → Iso (T.Trace w t x) (T′.Trace w t x)
  trace w t x = iso (write w t x) (read w t x)
    (L.Round.exact {w} {t} {x} {w} {t} {x} (λ z _ → z) (λ z → z C.origin) (λ _ → refl))
    (M.Round.exact {w} {t} {x} {w} {t} {x} (λ z → z C.origin) (λ z _ → z)
      (forth (C.represent V (Fib B w t x))))

  module Higher w t x = Orders (trace w t x)

  module Forward = Transfer T.computation T′.computation trace
    (λ {w} {v} f {t} {u} e {x} {y} p z →
       trans (L.Post.exact {w} {t} {x} f e p (λ a _ → a) z)
             (L.Pre.exact f e p {u} {y} (λ a _ → a) z))

  module Reverse = Transfer T′.computation T.computation
    (λ w t x → iso (read w t x) (write w t x) (forth (trace w t x)) (back (trace w t x)))
    (λ {w} {v} f {t} {u} e {x} {y} p z →
       trans (M.Post.exact {w} {t} {x} f e p (λ a → a C.origin) z)
             (M.Pre.exact f e p {u} {y} (λ a → a C.origin) z))

  module Fill (law : Laws A) (D : Transport A)
              (K : Over.Filling D B)
              (stable : Compare.Preserved D D stay (Guard.unchanged R S commands law D B) K K) where
    open Compare D D stay
    module Vary = Stable.Given R D P B K stable using (stable; module Comparison)
    K′ = Lift.fill-power R D P B K
    module Old = Guard.Lift R S commands law D B K stable using (full)
    module New = Guard.Lift R S commands law D H K′ Vary.stable using (full)

    module Const = Vary.Comparison.Embed P
    module Eval = Vary.Comparison.Evaluate {P = P} C.origin
    module Inward = Transform R S commands law law D D stay {B = B} {B′ = H} Const.embed
      using (copy; module Stable)
    module Outward = Transform R S commands law law D D stay {B = H} {B′ = B} Eval.apply-at
      using (copy; module Stable)

    embed : Preserved Inward.copy Old.full New.full
    embed = Inward.Stable.full K K′ stable Vary.stable Const.preserves

    evaluate : Preserved Outward.copy New.full Old.full
    evaluate = Outward.Stable.full K′ K Vary.stable stable Eval.preserves

    -- Change of the auxiliary names and change of the ambient cube
    -- can be performed at once. Kδ is independently supplied on Bδ.
    module Reindex {Y} (δ : X → Dim Y) (W : Set) (τ : V → Dim W) where
      module Pδ = Pullback R δ D
      module F = Substitution R S commands law D B δ using (law′; B′; payload; module New)
      open Compare D Pδ.D′ Pδ.σ using () renaming (Preserved to Agrees)

      module Again (Kδ : Over.Filling Pδ.D′ F.B′)
                   (sδ : Compare.Preserved Pδ.D′ Pδ.D′ stay F.New.unchanged Kδ Kδ)
                   (agrees : Agrees F.payload K Kδ) where
        module U′ = Stable.Given R Pδ.D′ (C.Shape W) F.B′ Kδ sδ using (stable)
        module Both = ChangeProbe R D Pδ.D′ Pδ.σ {g = F.payload} {K} {Kδ} agrees
        J = power (C.Shape W) F.B′
        K″ = Lift.fill-power R Pδ.D′ (C.Shape W) F.B′ Kδ

        change : Compare.Action D Pδ.D′ Pδ.σ H J
        change a refl z = z ∘ C.specialize τ

        pure : Agrees change K′ K″
        pure = Both.Both.preserves (C.specialize τ) change (λ { a refl x z → refl })

        module Mapped = Transform R S commands law F.law′ D Pδ.D′ Pδ.σ {B = H} {B′ = J} change using (module Stable)
        open Mapped.Stable K′ K″ Vary.stable U′.stable pure public using (finite; full)

    module Represented {l} (old : Product T.computation l) =
      Forward.Represented D Old.full New.full Inward.copy (λ a t x → refl) embed old
