{-# OPTIONS --safe --without-K #-}

-- Classify a single line of related values with both of its
-- endpoint attachments. Allow higher comparison data on that
-- line. Projecting either run recovers the original edge.
module Cartesian.PairedEdges where

open import Foundation
open import Cartesian.Faces using (Dim; end)
open import Cartesian.Paired
open import Cartesian.Relations using (move)
open import Cartesian.PairedEquality using (module From)
open import Cartesian.PointedEdges using (module Edges)
open import Cartesian.Higher using (Iso; iso; encode; decode; back; forth; rebase; compose)
open import PathRules using (Rules)

module For (M : Rules) (V : Set) {J i} (A : Pair J i) where
  module F = Edges M V (left A) using (Table; Parts; separate; join; recover; side; classify; Boundary)
  module G = Edges M V (right A) using (Table; Parts; separate; join; recover; side; classify; Boundary)
  open From V A using (Path)
  Table = Σ F.Table λ f → Σ G.Table λ g → relates A (fst f) (fst g)
  table : Value (pull {K = J × Dim V} fst A) → Table
  table (together (x , f) (y , g) r) = (x , (λ α v → f (α , v))) , (y , (λ α v → g (α , v))) , r
  side : Table → Bool → Value A
  side (f , g , r) b = together (F.side f b) (G.side g b) r
  Boundary : Value A → Value A → Table → Set i
  Boundary a b t = (side t false ≡ a) × (side t true ≡ b)
  Edge : Value A → Value A → Set i
  Edge a b = Σ Table (Boundary a b)

  private
    Parts = Σ F.Parts λ f → Σ G.Parts λ g → relates A (fst f) (fst g)
    split : Iso Table Parts
    encode split (f , g , r) = F.separate f , G.separate g , r
    decode split (f , g , r) = F.join f , G.join g , r
    back split (f , g , r) = cong₂ (λ l k → (fst f , l) , (fst g , k) , r) (F.recover f) (G.recover g)
    forth split t = refl

    Ends : Value A → Value A → Parts → Set i
    Ends a b t = Boundary a b (decode split t)
    read : ∀ a b → Σ Parts (Ends a b) → Value (Path a b)
    read ._ ._ (((x , _ , _ , f) , (y , _ , _ , g) , _) , refl , refl) =
      together (refl , f) (refl , g) refl
    write : ∀ a b → Value (Path a b) → Σ Parts (Ends a b)
    write (together (x , l) (y , k) r) (together (.x , l′) (.y , k′) ._)
      (together (refl , f) (refl , g) refl) = ((x , l , l′ , f) , (y , k , k′ , g) , r) , refl , refl
    from-parts : ∀ a b t → write a b (read a b t) ≡ t
    from-parts ._ ._ (z , refl , refl) = refl
    from-path : ∀ a b t → read a b (write a b t) ≡ t
    from-path (together (_ , _) (_ , _) _) (together (._ , _) (._ , _) ._) (together (refl , _) (refl , _) refl) = refl

  classify : ∀ a b → Iso (Edge a b) (Value (Path a b))
  classify a b = compose (rebase split (Ends a b))
    (iso (read a b) (write a b) (from-parts a b) (from-path a b))

  one : ∀ a b → Edge a b → Σ F.Table (F.Boundary (first a) (first b))
  one a b (t , l , r) = fst t , cong first l , cong first r
  two : ∀ a b → Edge a b → Σ G.Table (G.Boundary (second a) (second b))
  two a b (t , l , r) = fst (snd t) , cong second l , cong second r

  left-edge : ∀ a b p → one a b (decode (classify a b) p) ≡ decode (F.classify (first a) (first b)) (first p)
  left-edge (together (_ , _) (_ , _) _) (together (._ , _) (._ , _) ._) (together (refl , _) (refl , _) refl) = refl
  right-edge : ∀ a b p → two a b (decode (classify a b) p) ≡ decode (G.classify (second a) (second b)) (second p)
  right-edge (together (_ , _) (_ , _) _) (together (._ , _) (._ , _) ._) (together (refl , _) (refl , _) refl) = refl

  -- An equality on the competing tables needs information on
  -- the proof field as well. Its value is determined by the
  -- target witness and the *given* right endpoint attachments.
  module AtTarget (a b : Value A) where
    attach : Σ F.Table (F.Boundary (first a) (first b)) →
             Σ G.Table (G.Boundary (second a) (second b)) → Table
    attach (f , _ , u) (g , _ , v) =
      f , g , move (relates A) (sym (cong fst u)) (sym (cong fst v)) (holds b)

    private
      arrive : ∀ t c (p : side t true ≡ c) →
        snd (snd t) ≡ move (relates A)
          (sym (cong fst (cong first p))) (sym (cong fst (cong second p))) (holds c)
      arrive t ._ refl = refl
    recover : ∀ e → fst e ≡ attach (one a b e) (two a b e)
    recover (t , _ , p) = cong (λ r → fst t , fst (snd t) , r) (arrive t b p)
