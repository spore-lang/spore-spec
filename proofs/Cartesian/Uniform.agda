{-# OPTIONS --safe --without-K #-}

-- A box is supplied at every substitution, including those which first
-- enable a wall. Fillers must commute with every further substitution.
module Cartesian.Uniform where

open import Foundation
open import Cartesian.Faces
open import Cartesian.Filling using (Box)
open Box

private
  variable
    X Y : Set
    i j : Level

record World (X : Set) : Set₁ where
  constructor world
  field
    Names : Set
    env : X → Dim Names
open World public

Coord : World X → Set
Coord w = Dim (Names w)

record _⇒_ (w v : World X) : Set where
  constructor move
  field
    ren : Names w → Coord v
    base : ∀ x → act-dim ren (env w x) ≡ env v x
open _⇒_ public

generic : World X
generic = world _ var

to : (w : World X) → generic ⇒ w
to w = move (env w) (λ _ → refl)

fresh : World X → World X
fresh w = world (⊤ +ᵈ Names w) (embed ∘ env w)

specialize-embed : (s t : Dim X) → act-dim (merge (λ (_ : ⊤) → t) var) (embed s) ≡ s
specialize-embed (end _) _ = refl
specialize-embed (var _) _ = refl

use : {w : World X} → Coord w → fresh w ⇒ w
use {w = w} t = move (merge (λ _ → t) var) (λ x → specialize-embed (env w x) t)

start : Dim X → (w : World X) → Coord w
start r w = act-dim (env w) r

at-source : {w v : World X} (f : w ⇒ v) (r : Dim X) →
            act-dim (ren f) (start r w) ≡ start r v
at-source f (end _) = refl
at-source f (var x) = base f x

Side : Cof X → World X → Set
Side φ w = Active φ (env w)

extend : (φ : Cof X) (w : World X) → Side φ w → Side φ (fresh w)
extend (surface a) w = weaken a
  where
    weaken : (b : Face _) → Holds b (env w) → Holds b (env (fresh w))
    weaken (const true) p = p
    weaken (const false) ()
    weaken (at _ _) p = cong embed p
    weaken (meet b c) (p , q) = weaken b p , weaken c q
    weaken (join b c) (inl p) = inl (weaken b p)
    weaken (join b c) (inr q) = inr (weaken c q)
extend (diagonal r s) w p =
  trans (widen r) (trans (cong embed p) (sym (widen s)))
  where
    widen : ∀ i → start i (fresh w) ≡ embed (start i w)
    widen (end _) = refl
    widen (var _) = refl
extend (both φ ψ) w (p , q) = extend φ w p , extend ψ w q
extend (either φ ψ) w (inl p) = inl (extend φ w p)
extend (either φ ψ) w (inr q) = inr (extend ψ w q)

-- Only the action is needed for preservation of uniform composition.
-- It may change the payload, even when the two coordinates coincide.
record Line (X : Set) (i : Level) : Set (lsuc i) where
  field
    El : (w : World X) → Coord w → Set i
    res : ∀ {w v} (f : w ⇒ v) {t u} → act-dim (ren f) t ≡ u → El w t → El v u
open Line public

record Tube (A : Line X i) (r : Dim X) (φ : Cof X) : Set (lsuc i) where
  field
    box : (w : World X) → Box (El A w) (Side φ w) (start r w)
    base-res : ∀ {w v} (f : w ⇒ v) →
               res A f (at-source f r) (cap (box w)) ≡ cap (box v)
    wall-res : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u) p q →
               res A f e (wall (box w) t p) ≡ wall (box v) u q
open Tube public

record Filler {A : Line X i} {r : Dim X} {φ : Cof X} (b : Tube A r φ) : Set (lsuc i) where
  field
    fill : (w : World X) (t : Coord w) → El A w t
    same : ∀ w → fill w (start r w) ≡ cap (box b w)
    on-wall : ∀ w t p → fill w t ≡ wall (box b w) t p
    natural : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u) →
              res A f e (fill w t) ≡ fill v u

  after-diagonal : (s : Dim X) (w : World X) (e : start r w ≡ start s w) →
                   fill w (start s w) ≡ subst (El A w) e (cap (box b w))
  after-diagonal s w = along
    where
      along : ∀ {t} (p : start r w ≡ t) → fill w t ≡ subst (El A w) p (cap (box b w))
      along refl = same w
open Filler public

Kan : Line X i → Set (lsuc i)
Kan A = ∀ {r φ} (b : Tube A r φ) → Filler b

-- The two ends of every attachment come from the same section.
-- This constructs the input of a Kan operation, independently of it.
module SectionsOf {X i} (A : Line X i) where
  Values : Set (lsuc lzero ⊔ i)
  Values = (w : World X) (t : Coord w) → El A w t

  Moves : Values → Set (lsuc lzero ⊔ i)
  Moves z = ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u) →
            res A f e (z w t) ≡ z v u

  tube : (z : Values) → Moves z → ∀ r φ → Tube A r φ
  cap (box (tube z h r φ) w) = z w (start r w)
  wall (box (tube z h r φ) w) t _ = z w t
  attach (box (tube z h r φ) w) _ = refl
  agree (box (tube z h r φ) w) _ _ _ = refl
  base-res (tube z h r φ) {w} f = h f {start r w} (at-source f r)
  wall-res (tube z h r φ) f {t} e _ _ = h f {t} e

-- Sufficient data for lines whose two readings of one fresh
-- section are related by transport. This is stronger than Kan.
record AxisTransport (A : Line X i) : Set (lsuc i) where
  private
    read : ∀ w (t : Coord w) → El A (fresh w) (var (bound tt)) → El A w t
    read w t = res A (use {w = w} t) {var (bound tt)} refl

  field
    slide : ∀ w s t → El A w s → El A w t
    stays : ∀ w s x → slide w s s x ≡ x
    specializes : ∀ w s t g → slide w s t (read w s g) ≡ read w t g
    square : ∀ {w v} (f : w ⇒ v) {s t u d}
             (p : act-dim (ren f) s ≡ u) (q : act-dim (ren f) t ≡ d) x →
             res A f q (slide w s t x) ≡ slide v u d (res A f p x)

  private
    compare : ∀ w s t g {x y} → read w s g ≡ x → read w t g ≡ y → slide w s t x ≡ y
    compare w s t g refl refl = specializes w s t g

  whole : Kan A
  fill (whole {r} b) w t = slide w (start r w) t (cap (box b w))
  same (whole {r} b) w = stays w (start r w) _
  on-wall (whole {r} {φ} b) w t h =
    let z = var (bound tt)
        s = start r w
        p = extend φ w h
    in compare w s t (wall (box b (fresh w)) z p)
         (trans (wall-res b (use s) {z} refl p h) (attach (box b w) h))
         (wall-res b (use t) {z} refl p h)
  natural (whole {r} b) {w} {v} f {t} {u} e =
    trans (square f {start r w} {t} (at-source f r) e _) (cong (slide v (start r v) u) (base-res b f))

  -- The same argument applies to any filler, including off the walls.
  determined : ∀ {r φ} (b : Tube A r φ) (d : Filler b) w t → fill (whole b) w t ≡ fill d w t
  determined {r} b d w t =
    let z = var (bound tt)
        s = start r w
    in compare w s t (fill d (fresh w) z)
         (trans (natural d (use s) {z} refl) (same d w)) (natural d (use t) {z} refl)

-- Compare two independently filled diagrams. This extra law distinguishes
-- restricting the answer from running the algorithm again on restricted
-- inputs. It also expresses forgetting one observation step.
record Index (X Y : Set) : Set₁ where
  field
    coord : Dim X → Dim Y
    extent : Cof X → Cof Y
    back : World Y → World X
    link : (w : World Y) → Coord (back w) → Coord w → Set
    source : ∀ r w → link w (start r (back w)) (start (coord r) w)
open Index public

record Change (d : Index X Y) (A : Line X i) (B : Line Y j) : Set (lsuc (i ⊔ j)) where
  field
    apply : ∀ w {t u} → link d w t u → El A (back d w) t → El B w u
open Change public

record Matches {d : Index X Y} {A : Line X i} {B : Line Y j} {r φ}
               (f : Change d A B) (b : Tube A r φ) (c : Tube B (coord d r) (extent d φ)) : Set (lsuc (i ⊔ j)) where
  field
    caps : ∀ w → apply f w (source d r w) (cap (box b (back d w))) ≡ cap (box c w)
    walls : ∀ w {t u} (e : link d w t u) p q →
            apply f w e (wall (box b (back d w)) t p) ≡ wall (box c w) u q
open Matches public

-- Compare the results in the fibre, independently of boundary witnesses.
Preserves : {d : Index X Y} {A : Line X i} {B : Line Y j} → Change d A B → Kan A → Kan B → Set (lsuc (i ⊔ j))
Preserves {d = d} {A = A} {B = B} f K L =
  ∀ {r φ} {b : Tube A r φ} {c : Tube B (coord d r) (extent d φ)} → Matches f b c →
  ∀ w {t u} (e : link d w t u) → apply f w e (fill (K b) (back d w) t) ≡ fill (L c) w u

-- A restriction between ambient cubes. At σ the restricted tube inspects
-- the original at σ · δ, including newly active faces.
pull : (X → Dim Y) → World Y → World X
pull δ w = world (Names w) (env w · δ)

pull-map : (δ : X → Dim Y) {w v : World Y} → w ⇒ v → pull δ w ⇒ pull δ v
pull-map δ f = move (ren f) (λ x → at-source f (δ x))

reindex : (δ : X → Dim Y) → Line X i → Line Y i
El (reindex δ A) w = El A (pull δ w)
res (reindex δ A) f = res A (pull-map δ f)

sub : (X → Dim Y) → Index X Y
coord (sub δ) = act-dim δ
extent (sub δ) = restrict δ
back (sub δ) = pull δ
link (sub δ) _ = _≡_
source (sub δ) r w = sym (act-assoc (env w) δ r)

restriction : (δ : X → Dim Y) (A : Line X i) → Change (sub δ) A (reindex δ A)
apply (restriction δ A) w e = subst (El A (pull δ w)) e

-- A change of observation depth leaves dimensions and faces untouched.
fixed : Index X X
coord fixed = id
extent fixed = id
back fixed = id
link fixed _ = _≡_
source fixed _ _ = refl

restrict-side : ∀ (δ : X → Dim Y) φ w → Side φ (pull δ w) → Side (restrict δ φ) w
restrict-side δ (surface a) w = restrict-in a δ (env w)
restrict-side δ (diagonal r s) w p = trans (sym (source (sub δ) r w))
  (trans p (source (sub δ) s w))
restrict-side δ (both a b) w (p , q) = restrict-side δ a w p , restrict-side δ b w q
restrict-side δ (either a b) w (inl p) = inl (restrict-side δ a w p)
restrict-side δ (either a b) w (inr p) = inr (restrict-side δ b w p)

module FacesOf {X Y} (δ : X → Dim Y) where
  original : ∀ φ w → Side (restrict δ φ) w → Side φ (pull δ w)
  original (surface a) w = restrict-out a δ (env w)
  original (diagonal r s) w e = trans (source (sub δ) r w)
    (trans e (sym (source (sub δ) s w)))
  original (both φ ψ) w (p , q) = original φ w p , original ψ w q
  original (either φ ψ) w (inl p) = inl (original φ w p)
  original (either φ ψ) w (inr q) = inr (original ψ w q)

-- Identities and composites are stated on elements, with the chosen
-- Cartesian coordinate equality. No equality of substitution proofs.
id-dim : (t : Dim X) → act-dim var t ≡ t
id-dim (end _) = refl
id-dim (var _) = refl

keep : (w : World X) → w ⇒ w
keep w = move var (λ x → id-dim (env w x))

chain : {w v z : World X} (f : w ⇒ v) (g : v ⇒ z) → w ⇒ z
chain {w = w} f g = move (ren g · ren f) λ x →
  trans (sym (act-assoc (ren g) (ren f) (env w x))) (trans (cong (act-dim (ren g)) (base f x)) (base g x))

join-coord : ∀ {w v z : World X} (f : w ⇒ v) (g : v ⇒ z) {t u h} →
             act-dim (ren f) t ≡ u → act-dim (ren g) u ≡ h → act-dim (ren (chain f g)) t ≡ h
join-coord f g {t} p q = trans (sym (act-assoc (ren g) (ren f) t)) (trans (cong (act-dim (ren g)) p) q)

-- A projection forgetting one fresh name splits every choice
-- of its value. Keep the proofs on the base names as well.
module FreshName (w : World X) where
  lifted : ∀ t → act-dim (λ i → var (free i)) t ≡ embed {⊤} {Names w} t
  lifted (end _) = refl
  lifted (var _) = refl

  weaken : w ⇒ fresh w
  ren weaken x = var (free x)
  base weaken x = lifted (env w x)

  module Use (t : Coord w) where
    reduce : ∀ s → act-dim (ren (use {w = w} t)) (act-dim (ren weaken) s) ≡ s
    reduce (end _) = refl
    reduce (var _) = refl
    same-dim : ∀ s → join-coord weaken (use t) {s} refl (reduce s) ≡ id-dim s
    same-dim (end _) = refl
    same-dim (var _) = refl
    same-base : ∀ x → base (chain weaken (use t)) x ≡ id-dim (env w x)
    same-base x with env w x
    ... | end _ = refl
    ... | var _ = refl

record Laws (A : Line X i) : Set (lsuc i) where
  field
    unit : ∀ w t (a : El A w t) → res A (keep w) (id-dim t) a ≡ a
    comp : ∀ {w v z} (f : w ⇒ v) (g : v ⇒ z) {t u h}
             (p : act-dim (ren f) t ≡ u) (q : act-dim (ren g) u ≡ h) (a : El A w t) →
             res A g q (res A f p a) ≡ res A (chain f g) (join-coord f g {t} p q) a
open Laws public

-- Forgetting one time step before or after restricting dimensions.
Square : {A : Line X i} {B : Line X j} → Change fixed A B → Set (lsuc lzero ⊔ i ⊔ j)
Square {A = A} {B = B} d =
  ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u) (a : El A w t) →
    apply d v refl (res A f e a) ≡ res B f e (apply d w refl a)

-- D-kan. Coercion has the empty extent. Homogeneous composition is
-- filling on a line constant in its last coordinate.
module Operations {X i} {A : Line X i} (K : Kan A) where
  vacant : Cof X
  vacant = surface (const false)

  empty-tube : ∀ {r} (a : ∀ w → El A w (start r w)) →
               (∀ {w v} (f : w ⇒ v) → res A f (at-source f r) (a w) ≡ a v) →
               Tube A r vacant
  cap (box (empty-tube a h) w) = a w
  wall (box (empty-tube a h) w) t ()
  attach (box (empty-tube a h) w) ()
  agree (box (empty-tube a h) w) t ()
  base-res (empty-tube a h) = h
  wall-res (empty-tube a h) f e ()

  coerce : ∀ {r} → Tube A r vacant → (s : Dim X) → ∀ w → El A w (start s w)
  coerce b s w = fill (K b) w (start s w)

  coerce-same : ∀ {r} (b : Tube A r vacant) w → coerce b r w ≡ cap (box b w)
  coerce-same b = same (K b)

-- Applying a natural comparison to boundary data gives an actual
-- pulled-back tube. The new line need not be definitionally equal
-- to the old representation restricted to the smaller context.
module ChangeTube {X Y i j} {P : Line X i} {Q : Line Y j}
                  (δ : X → Dim Y) (change : Change (sub δ) P Q)
                  (natural-change : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u)
                                    (g : El P (pull δ w) t) →
                    res Q f e (apply change w refl g) ≡ apply change v refl (res P (pull-map δ f) e g)) where
  private
    old = FacesOf.original δ

  tube : ∀ {φ} r → Tube P r φ → Tube Q (act-dim δ r) (restrict δ φ)
  cap (box (tube r b) w) = apply change w (source (sub δ) r w) (cap (box b (pull δ w)))
  wall (box (tube {φ} r b) w) t h = apply change w refl (wall (box b (pull δ w)) t (old φ w h))
  attach (box (tube {φ} (end _) b) w) h = cong (apply change w refl) (attach (box b (pull δ w)) (old φ w h))
  attach (box (tube {φ} (var _) b) w) h = cong (apply change w refl) (attach (box b (pull δ w)) (old φ w h))
  agree (box (tube {φ} r b) w) t h k = cong (apply change w refl) (agree (box b (pull δ w)) t (old φ w h) (old φ w k))
  base-res (tube (end a) b) {w} {v} f = trans
    (natural-change f {end a} refl (cap (box b (pull δ w))))
    (cong (apply change v refl) (base-res b (pull-map δ f)))
  base-res (tube (var x) b) {w} {v} f = trans
    (natural-change f (at-source f (δ x)) (cap (box b (pull δ w))))
    (cong (apply change v refl) (base-res b (pull-map δ f)))
  wall-res (tube {φ} r b) {w} {v} f {t} e h k = trans
    (natural-change f e (wall (box b (pull δ w)) t (old φ w h)))
    (cong (apply change v refl) (wall-res b (pull-map δ f) e (old φ w h) (old φ v k)))

  match : ∀ {r φ} (b : Tube P r φ) → Matches change b (tube r b)
  caps (match b) w = refl
  walls (match {φ = φ} b) w {t} refl h k = cong (apply change w refl) (agree (box b (pull δ w)) t h (old φ w k))

  -- A matched tube need not be definitionally the pullback.
  -- Map any filler into it before comparing the two algorithms.
  image : ∀ {r φ} {b : Tube P r φ} {c} → Matches change b c → Filler b → Filler c
  fill (image m d) w t = apply change w refl (fill d (pull δ w) t)
  same (image {end _} m d) w = trans (cong (apply change w refl) (same d (pull δ w))) (caps m w)
  same (image {var _} m d) w = trans (cong (apply change w refl) (same d (pull δ w))) (caps m w)
  on-wall (image {φ = φ} m d) w t p = trans
    (cong (apply change w refl) (on-wall d (pull δ w) t (old φ w p)))
    (walls m w refl (old φ w p) p)
  natural (image m d) {w} {v} f {t} e = trans (natural-change f {t} e (fill d (pull δ w) t))
    (cong (apply change v refl) (natural d (pull-map δ f) e))

  by-uniqueness : (K : Kan P) (L : Kan Q) →
    (∀ {r φ} (c : Tube Q r φ) (d : Filler c) w t → fill (L c) w t ≡ fill d w t) →
    Preserves change K L
  by-uniqueness K L unique {b = b} {c} m w {t} refl = sym (unique c (image m (K b)) w t)

  substitute : {K : Kan P} {L : Kan Q} → Preserves change K L →
               ∀ {r φ} (b : Tube P r φ) w t →
               apply change w refl (fill (K b) (pull δ w) t) ≡ fill (L (tube r b)) w t
  substitute stable b w t = stable (match b) w {t} refl

  on-restricted-wall : {K : Kan P} {L : Kan Q} → Preserves change K L →
                       ∀ {r φ} (b : Tube P r φ) w t (p : Side (restrict δ φ) w) →
                       apply change w refl (fill (K b) (pull δ w) t) ≡ wall (box (tube r b) w) t p
  on-restricted-wall {K} {L} stable {r} b w t p =
    trans (substitute {K} {L} stable b w t) (on-wall (L (tube r b)) w t p)

-- Ordinary restriction is the same construction with no change
-- of representation. A side can first become active after δ.
module Pull {X Y i} {A : Line X i} (δ : X → Dim Y) where
  open FacesOf δ public using (original)
  private
    module T = ChangeTube δ (restriction δ A) (λ f e g → refl)

  tube : ∀ {r φ} → Tube A r φ → Tube (reindex δ A) (act-dim δ r) (restrict δ φ)
  tube {r} = T.tube r
  matches = T.match
