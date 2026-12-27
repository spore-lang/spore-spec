{-# OPTIONS --safe --without-K #-}

-- Construct hcom walls from the checked system of based paths.
-- Recompute after substitution and recover the selected path
-- with its endpoint attachments on a newly active face.
module Cartesian.PathSystem where

open import Foundation
open import Cartesian.Faces using (Dim; end; var; Cof; either; diagonal; Active; restrict; act-dim; act-assoc; _·_)
open import Cartesian.CheckSystem using (Cover; one; union; pick; Compatible)
open import Cartesian.Decision using (Decide; module Test)
open import Cartesian.Uniform using (world; restrict-side; module Pull)
open import Cartesian.Pointed using (Type; El; forget; pull)
open import Cartesian.PointedEquality using (module Lines)
open import Cartesian.PointedEdges using (module Edges)
open import Cartesian.Higher using (encode)
open import Cartesian.OpenBox using (module Row)
open import Cartesian.FixedTerms using (module For)
open import Cartesian.Filling using (module Composition)
open import Cartesian.ProbeTypes using (module Model)
open import PathRules using (Rules; module Derived)

private
  variable
    X Y L V : Set
    φ : Cof X

shift : (δ : X → Dim Y) → Cover X L φ → Cover Y L (restrict δ φ)
shift δ (one l) = one l
shift δ (union c d) = union (shift δ c) (shift δ d)

same-label : (δ : X → Dim Y) (c : Cover X L φ) (α : Y → Dim V) (p : Active φ (α · δ)) →
  pick c (α · δ) p ≡ pick (shift δ c) α (restrict-side δ φ (world V α) p)
same-label δ (one _) _ _ = refl
same-label δ (union c d) α (inl p) = same-label δ c α p
same-label δ (union c d) α (inr q) = same-label δ d α q

-- Read a based path in the fibre over its source. The far end
-- has to be brought back along the actual shared equality.
private
  mark : ∀ {i} {Z : Set i} {x y : Z} (H : Z → Set i) →
         H x → H y → x ≡ y → (V → H x) → Dim V → H x
  mark H u v p h (end false) = u
  mark H u v p h (end true) = subst H (sym p) v
  mark H u v p h (var w) = h w

module Edge (M : Rules) (V : Set) {J i} (A : Type J i) (a : El A) where
  open Lines V using (Path)
  module E = Edges M V A using (Table; classify; side; Boundary)
  H = snd (forget A)

  read : (b : El A) → El (Path A a b) → ∀ α → Dim V → H α (fst a)
  read b p α = mark (H α) (snd a α) (snd b α) (fst p) (snd p α)

  target : ∀ b p → E.side (fst a , read b p) true ≡ b
  target (._ , _) (refl , _) = refl

  -- Recover the path itself. A shared loop, for instance, must
  -- survive even if the end values and all interior marks coincide.
  recover : ∀ b p → encode (E.classify a b) ((fst a , read b p) , refl , target b p) ≡ p
  recover (._ , _) (refl , _) = refl

  complete : ∀ b p (h : ∀ α → Dim V → H α (fst a)) → h ≡ read b p →
    Σ (E.Boundary a b (fst a , h)) λ q → encode (E.classify a b) ((fst a , h) , q) ≡ p
  complete b p ._ refl = (refl , target b p) , recover b p

module Based (M : Rules) {V} (eq : Decide V) {X L i} {φ : Cof X}
             (c : Cover X L φ) (agree : Compatible c)
             (A : Type (X → Dim V) i) (a : El A) (b : L → El A)
             (path : ∀ l → El (Lines.Path V A a (b l))) where
  open Derived M using (funext)
  open Test eq using (active?)
  open Edge M V A a using (read; target; H; module E; complete)
  module R α = Row.AtSource eq (λ _ → snd A α) (end false) (fst a) (snd a α)
    using (Wall; System; module System)
  module F α = For.Reading M eq (snd A α) (fst a) (snd a α)
    using (solve; module Aligned; module Op)

  branch : ∀ α → L → R.Wall α
  branch α l = (fst a , read (b l) (path l) α) , refl

  walls : ∀ α → R.System α (Active φ α)
  R.System.side (walls α) p = branch α (pick c α p)
  R.System.agree (walls α) p q = cong (branch α) (agree α p q)

  fill : ∀ α → Dim V → H α (fst a)
  fill α = F.solve α (walls α) (active? φ α)
  value : Dim X → El A
  value t = fst a , λ α → fill α (act-dim α t)
  initial : value (end false) ≡ a
  initial = cong (fst a ,_) (funext λ α → Composition.same
    (F.Op.hcom α (active? φ α)) (F.Aligned.aligned α _ (walls α)))

  applied : ∀ α (p : Active φ α) t → let l = pick c α p in
    fill α t ≡ read (b l) (path l) α t
  applied α p t = Composition.on-wall
    (F.Op.hcom α (active? φ α)) (F.Aligned.aligned α _ (walls α)) t p

  arrives : ∀ α (p : Active φ α) → let l = pick c α p in
    (fst a , fill α (end true)) ≡ (fst (b l) , snd (b l) α)
  arrives α p = trans (cong (fst a ,_) (applied α p (end true)))
    (cong (λ v → fst v , snd v α) (target (b (pick c α p)) (path (pick c α p))))

  -- This may become true for the first time after a diagonal
  -- substitution. Retain the attachments used for classification.
  module Full (l : L) (present : ∀ α → Σ (Active φ α) λ p → pick c α p ≡ l) where
    entire : fill ≡ read (b l) (path l)
    entire = funext λ α → funext λ t → trans (applied α (fst (present α)) t)
      (cong (λ k → read (b k) (path k) α t) (snd (present α)))
    boundary = fst (complete (b l) (path l) fill entire)
    endpoint : value (end true) ≡ b l
    endpoint = snd boundary
    classified : encode (E.classify a (b l)) ((fst a , fill) , boundary) ≡ path l
    classified = snd (complete (b l) (path l) fill entire)

module Change (M : Rules) {V} (eq : Decide V) {X Y L i} {φ : Cof X}
              (c : Cover X L φ) (agree : Compatible c)
              (A : Type (X → Dim V) i) (a : El A) (b : L → El A)
              (path : ∀ l → El (Lines.Path V A a (b l))) (δ : X → Dim Y) where
  open Test eq using (active?)
  open Derived M using (funext)
  private
    module Real = Model.Realize M eq (forget A) using (object)
    module Original = Pull {A = Real.object} δ using (original)
    old : ∀ {W} (α : Y → Dim W) → Active (restrict δ φ) α → Active φ (α · δ)
    old {W} α = Original.original φ (world W α)

    back-label : ∀ {W} (d : Cof X) (k : Cover X L d) (α : Y → Dim W) p →
      pick k (α · δ) (Original.original d (world W α) p) ≡ pick (shift δ k) α p
    back-label d (one _) α p = refl
    back-label (either _ _) (union d e) α (inl p) = back-label _ d α p
    back-label (either _ _) (union d e) α (inr p) = back-label _ e α p

  compatible : Compatible (shift δ c)
  compatible α p q = trans (sym (back-label φ c α p))
    (trans (agree (α · δ) (old α p) (old α q)) (back-label φ c α q))

  pull-value : ∀ {k} (T : Type (X → Dim V) k) → El T → El (pull (λ α → α · δ) T)
  pull-value T x = fst x , λ α → snd x (α · δ)

  module First = Based M eq c agree A a b path using (fill; value; module F; walls)
  A′ = pull (λ α → α · δ) A
  a′ = pull-value A a
  b′ = pull-value A ∘ b
  path′ = λ l → pull-value (Lines.Path V A a (b l)) (path l)
  module Next = Based M eq (shift δ c) compatible A′ a′ b′ path′
    using (fill; value; walls; module Full; module F)

  stable : ∀ α t → First.fill (α · δ) t ≡ Next.fill α t
  stable α = First.F.Op.stable (α · δ)
    (First.F.Aligned.aligned (α · δ) _ (First.walls (α · δ)))
    (Next.F.Aligned.aligned α _ (Next.walls α))
    (restrict-side δ φ (world V α)) (old α) refl
    (λ t p → cong (λ l → Edge.read M V A a (b l) (path l) (α · δ) t) (same-label δ c α p))
    (active? φ (α · δ)) (active? (restrict δ φ) α)

  project : ∀ t → pull-value A (First.value t) ≡ Next.value (act-dim δ t)
  project t = cong (fst a ,_) (funext λ α → trans (stable α (act-dim (α · δ) t))
    (cong (Next.fill α) (sym (act-assoc α δ t))))

  -- Reclassify the original fill after substitution. Both endpoint
  -- attachments are part of the conclusion, not implicit choices.
  module Full (l : L) (present : ∀ α → Σ (Active (restrict δ φ) α) λ p → pick (shift δ c) α p ≡ l) where
    module F = Next.Full l present using (entire)
    module Line = Edge M V A′ a′ using (complete; module E)
    restricted = λ α → First.fill (α · δ)
    evidence = Line.complete (b′ l) (path′ l) restricted
      (trans (funext λ α → funext (stable α)) F.entire)
    recovered = encode (Line.E.classify a′ (b′ l)) ((fst a′ , restricted) , fst evidence)
    classified : recovered ≡ path′ l
    classified = snd evidence

module Diagonal (M : Rules) {V} (eq : Decide V) {i} (A : Type (Bool → Dim V) i)
                (a b : El A) (p : El (Lines.Path V A a b)) where
  face = diagonal (var false) (var true)
  inactive : ¬ Active face var
  inactive ()
  δ : Bool → Dim ⊤
  δ _ = var tt
  module F = Change M eq {φ = face} (one tt) (λ _ _ _ → refl) A a (λ _ → b) (λ _ → p) δ
    using (module Full; project)
  open F.Full tt (λ _ → refl , refl) public using (recovered; classified)
