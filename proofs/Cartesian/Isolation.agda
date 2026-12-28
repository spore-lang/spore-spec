{-# OPTIONS --safe --without-K #-}

-- Isolation for an inhabited result. A protected closure may be
-- passed to a pure consumer, but two arbitrary implementations give
-- the same pure Boolean answer. Running them can tell them apart.
module Cartesian.Isolation where

open import Foundation
open import Cartesian.Paired hiding (D)
open import Cartesian.PairedUnivalence using (maps; act; module Pred; module Types; module Coercion)
open import Cartesian.PairedEquality using (module From)
import Cartesian.Pointed as P
open import Cartesian.Pointed using (Type; El; Family; reset; product; module Runtime)
open import Cartesian.PointedGlue using (Univalence)
open import Cartesian.ProtectedTerms using () renaming (module Effect to Bodies)
open import Cartesian.Traces using (module Trees)
open import Cartesian.Guarded using (module Model)
open import Cartesian.Container using (IsSet)
open import Cartesian.Faces using (Dim)
open import Cartesian.Decision using (Decide)
open import Task.Tree using (Signature; Command)
open import PathRules using (Rules)

private
  variable
    J : Set
    i j : Level

discrete : Set → (J : Set) → Pair J lzero
discrete X J = pair A A _≡_
  where
    A : Type J lzero
    A = X , λ _ _ → reset ⊤ tt

module For (M : Rules) (S : Signature) (s : IsSet (Command S)) where
  open Runtime M S s using (arrow; module With)
  module F = Effect M S s using (arrow; indistinguishable)
  module T = Trees M S s using (Program; module T)
  open Model M S s using (done)

  -- The allowed direction of purity subtyping. The mark at every
  -- returning leaf is exactly the mark computed by the pure term.
  open Bodies M S s public using (promote)

  compatible : (A : Pair J i) (D : FamilyAt A j) → Value (Π A D) → Value (F.arrow A D)
  compatible A D f = together (promote (left A) (L D) (first f)) (promote (right A) (R D) (second f))
    (λ _ _ _ → P.star)

  module Observe {J i j} (A : Pair J i) (D : FamilyAt A j) where
    C = F.arrow A D
    related : El (left C) → El (right C) → Value C
    related a b = together a b (F.indistinguishable A D (fst a) (fst b))

    -- This applies to all ordinary observations with diagonal
    -- output relation, also after higher-order pure preprocessing.
    with-result : ∀ X (k : Value (maps C (discrete X J))) (a : El (left C)) (b : El (right C)) →
      fst (first k) (fst a) ≡ fst (second k) (fst b)
    with-result X k a b = holds (act C (discrete X J) k (related a b))

    blind : ∀ X (k : Value (maps C (discrete X J))) (a b : El (left C)) →
            fst (first k) (fst a) ≡ fst (first k) (fst b)
    blind X k a b = trans (with-result X k a silent) (sym (with-result X k b silent))
      where silent = With.silent (right A) (R D)

  module Boolean (J : Set) where
    A = discrete ⊤ J
    B = discrete Bool J
    D = Cartesian.Paired.constant A B
    C = F.arrow A D
    module Use = Observe A D using (blind; related)
    module Call = With (left A) (L D) using (call; silent; quiet)
    unit : El (left A)
    unit = tt , λ _ → tt

    pure : Bool → El (left (Π A D))
    pure y = (λ _ → y) , λ _ _ _ → tt
    now : Bool → El (left C)
    now y = promote (left A) (L D) (pure y)

    returns : ∀ y → T.T.observe (Call.call (now y) unit) 1 ≡ (done , λ _ → y , λ _ → tt)
    returns y = refl

    private
      different : ¬ (false ≡ true)
      different ()

    no-force : (k : Value (maps C B)) → (∀ y → fst (first k) (fst (now y)) ≡ y) → ⊥
    no-force k ok = different (trans (sym (ok false)) (trans (Use.blind Bool k (now false) (now true)) (ok true)))

    no-demote : (k : Value (maps C (Π A D))) →
      (∀ f → fst (first k) (fst (promote (left A) (L D) f)) ≡ fst f) → ⊥
    no-demote k ok = different (trans (sym (cong (λ f → f tt) (ok (pure false))))
      (trans (trans (e false) (sym (e true))) (cong (λ f → f tt) (ok (pure true)))))
      where
        e : ∀ b → fst (first k) (fst (now b)) tt ≡ fst (second k) (fst (now true)) tt
        e b = holds k (fst (now b)) (fst (now true)) (holds (Use.related (now b) (now true))) tt tt refl

    -- Even an arbitrary equivalence (with no round-trip condition
    -- about promote) would surject onto both constant pure maps.
    P₀ = Π A D
    no-equivalence : ∀ V → Value (Pred.E V C P₀) → ⊥
    no-equivalence V e = different (trans (sym (compare false)) (compare true))
      where
        k = Pred.project V C P₀ e
        preimage = snd (fst (first e))
        oracle = fst (second k) (fst Call.silent) tt
        compare : ∀ y → oracle ≡ y
        compare y = trans (sym (holds k x (fst Call.silent)
            (F.indistinguishable A D x (fst Call.silent)) tt tt refl))
          (cong (λ f → f tt) (snd w))
          where
            w = fst (preimage (fst (pure y)))
            x = fst w

    module NoCast (V : Set) (u : Univalence lzero) where
      module N = Types M V u C P₀ using (P; forward)
      no-path : ¬ Value N.P
      no-path p = no-equivalence V (N.forward p)
      private
        code : Pair J lzero → Value (universe J lzero)
        code T = together (left T) (right T) (relates T)
        module I = From V (universe J lzero) (code C) using (Id; to-path)
      no-id : ¬ Value (I.Id (code P₀))
      no-id p = no-path (I.to-path (code P₀) p)

  -- Compare two actual computations after arbitrary higher
  -- transports. Every input can be replaced independently.
  module After {V} (eq : Decide V) {X i j} (u : Univalence (i ⊔ j))
               (A : Pair (X → Dim V) i) (D : FamilyAt A j)
               (Y : Pair (X → Dim V) (i ⊔ j)) where
    C = F.arrow A D
    B = discrete Bool (X → Dim V)
    module O = Observe A D using (related)
    module G = Coercion M eq u C Y using (coe; via-id; glue)
    module N = Types M V u C Y using (P)
    module WithObserver (k : Value (maps Y B)) (a : El (left C)) (b : El (right C)) where
      observes : Value Y → Set
      observes y = fst (first k) (fst (first y)) ≡ fst (second k) (fst (second y))
      transport : ∀ p → observes (G.coe p (O.related a b))
      transport p = holds (act Y B k (G.coe p (O.related a b)))
      converted : ∀ p → observes (G.via-id p (O.related a b))
      converted p = holds (act Y B k (G.via-id p (O.related a b)))
      glue : ∀ e → observes (G.glue e (O.related a b))
      glue e = holds (act Y B k (G.glue e (O.related a b)))
