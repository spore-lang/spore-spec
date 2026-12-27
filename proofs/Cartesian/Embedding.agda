{-# OPTIONS --safe --without-K #-}

-- Embed the previous higher pure family model into Pointed.Type.
-- At a chosen valuation keep the entire higher space as the shared
-- value. Local readings of the embedded types are contractible.
-- No such condition is imposed on the ambient universe.
module Cartesian.Embedding where

open import Foundation hiding (map)
open import Cartesian.Uniform hiding (back)
open import Cartesian.Faces using (Dim; act-dim)
open import Cartesian.Higher using (Iso; iso; compose; encode; decode; back; forth)
open import Cartesian.Presentation using (Equivalent; cells; commuting; put; get; at; tube; send;
  reflect; module From; module SquareOf)
open import Cartesian.Singular using (module Cubes; module Orders)
open import Cartesian.FamilySpace using (module Space)
open import Cartesian.Decision using (Decide)
open import Cartesian.Axis using (module Display)
open import Cartesian.Pointed using (Type; Unit; star; reset; forget; point)
import Cartesian.Pointed as P
import Cartesian.PointedKan as K
open import PathRules using (Rules; module Derived)

private
  variable
    X Y J : Set
    i j : Level

constant : ∀ {i} J → Set i → Type J i
constant {i} J Z = Z , λ _ _ → reset (Unit i) star

module For (M : Rules) {V} (eq : Decide V) {k} (I : Set k) (ends : Bool → I)
           (shrink : ∀ s → ends false ≡ s) where
  open Space M I ends shrink using (Context; center; local; path; change; module Family; module Reindex)
  open Cubes M I ends shrink using (origin)
  open Display M eq using (Place; read; rename)
  open K.Cubes M eq using () renaming (module For to LineOf)
  open Derived M using (funext)

  record Image {X i} (F : Context X → Set i) (j : Level) : Set (k ⊔ i ⊔ lsuc j) where
    field
      code : Context X → Type (Place X) j
      shared : ∀ a → Iso (fst (code a)) (F a)
      trivial : ∀ a α z u → point (code a) α z ≡ u
  open Image public

  embed : {X : Set} (F : Context X → Set i) → Image F i
  code (embed F) a = constant _ (F a)
  shared (embed F) a = iso id id (λ _ → refl) (λ _ → refl)
  trivial (embed F) a α z star = refl

  module AtPoint {X i j} (F : Context X → Set i) (A : Image F j) (a : Context X) where
    module L = Family F using (line; move-to; stays; twice; at-any; whole; determined)
    module U = LineOf (code A a) using (line; coe; module Fill; module Again)
    private
      e = shared A a
      put-tag : ∀ w t → fst (code A a) → El U.line w t
      put-tag w t z = z , λ ρ → point (code A a) (read w t ρ) z
      right : ∀ w t (x : El U.line w t) → put-tag w t (fst x) ≡ x
      right w t (z , h) = cong (z ,_) (funext λ ρ → trivial A a (read w t ρ) z (h ρ))

    equal : ∀ w t (x y : El U.line w t) → fst x ≡ fst y → x ≡ y
    equal w t x y p = trans (sym (right w t x)) (trans (cong (put-tag w t) p) (right w t y))

    -- Only the base of the original family is contractible.
    single : ∀ w t → Iso (F a) (El L.line w t)
    encode (single w t) z p = L.move-to z
    decode (single w t) g = L.move-to (g origin)
    back (single w t) z = trans (L.twice (local w t origin) z) (L.stays z)
    forth (single w t) g = funext λ p → trans (L.twice a (g origin)) (L.at-any w t g origin p)

    rep : Equivalent U.line L.line
    cells rep w t = compose (iso fst (put-tag w t) (right w t) (λ _ → refl)) (compose e (single w t))
    commuting rep {w} f {t} d x = funext λ p → sym (L.twice _ (encode e (fst x)))

    module Higher w t = Orders (cells rep w t)

    -- This whole image passes even the raw, pairwise box test.
    opaque
      whole : Kan U.line
      whole = From.transfer rep L.whole

    module Box {r φ} (b : Tube U.line r φ) where
      original = L.whole (tube (put rep) b)
      preserves : (d : Filler b) → ∀ w t → at (put rep) w t (fill d w t) ≡ fill original w t
      preserves d w t = sym (L.determined _ (send (put rep) b d) w t)
      determined : (d : Filler b) → ∀ w t → fill d w t ≡ fill (whole b) w t
      determined d w t = reflect rep w t (trans (preserves d w t) (sym (preserves (whole b) w t)))
      agreed : (h : U.Fill.Coherent b) → ∀ w t → fill (U.Fill.from-paths b h) w t ≡ fill (whole b) w t
      agreed h = determined (U.Fill.from-paths b h)

    -- Start instead with any old box. Read back the independently
    -- computed answer, at every subsequent substitution.
    recovers : ∀ {r φ} (b : Tube L.line r φ) w t →
      at (put rep) w t (fill (whole (tube (get rep) b)) w t) ≡ fill (L.whole b) w t
    recovers b w t = sym (L.determined b
      (Cartesian.Presentation.To.lower rep b (whole (tube (get rep) b))) w t)

  restrict-image : {X Y : Set} (F : Context X → Set i) → Image F j →
    (δ : X → Dim Y) → Image (F ∘ change δ) j
  code (restrict-image F A δ) b = P.pull (rename δ) (code A (change δ b))
  shared (restrict-image F A δ) b = shared A (change δ b)
  trivial (restrict-image F A δ) b α = trivial A (change δ b) (rename δ α)

  -- The chosen valuation need not be carried to the new one. In
  -- particular substituting the far endpoint changes the origin.
  module Across {X Y i j} (F : Context X → Set i) (A : Image F j)
      (δ : X → Dim Y) (a : Context X) (b : Context Y) where
    c = change δ b
    B = restrict-image F A δ
    module L = AtPoint F A a using (rep; whole; module U)
    module N = AtPoint (F ∘ change δ) B b using (rep; whole; module U; equal)
    module Original = Family F using (move-to; twice; stays)
    module Target = Family (F ∘ change δ) using (move-to)
    module O = Reindex F δ using (map; uniform; compatible)
    module R = L.U.Again δ using (conversion)

    -- Change the actual pointed code by this path, keeping all
    -- the structure on the local carriers.
    pulled : Context X → Type (Place Y) j
    pulled d = P.pull (rename δ) (code A d)
    code-path : pulled a ≡ code B b
    code-path = cong pulled (path a c)
    private
      Cell : ∀ w → Coord w → Type (Place Y) j → Set j
      Cell w t C = El (LineOf.line C) w t

    conversion : Change (sub δ) L.U.line N.U.line
    apply conversion w {t} {u} e x = subst (Cell w u) code-path (apply R.conversion w {t} e x)

    private
      top : ∀ w t {d} (p : a ≡ d) (x : Cell w t (pulled a)) →
        encode (shared A d) (fst (subst (Cell w t) (cong pulled p) x)) ≡
        Original.move-to (encode (shared A a) (fst x))
      top w t refl x = sym (Original.stays _)

    commute : ∀ w {t u} (e : t ≡ u) x →
      apply O.map w {t} e (at (put L.rep) (pull δ w) t x) ≡
      at (put N.rep) w u (apply conversion w {t} e x)
    commute w {t} {u} e x = funext λ p →
      let z = encode (shared A a) (fst x)
      in trans (Original.twice (local (pull δ w) t p) z)
           (sym (trans (cong Target.move-to (top w u (path a c) (apply R.conversion w {t} e x)))
             (trans (O.compatible {b} {local w u p} _) (Original.twice c z))))

    private
      moved : ∀ w t {d} (p : a ≡ d) (x : Cell w t (pulled a)) →
        fst (subst (Cell w t) (cong pulled p) x) ≡ subst (λ e → fst (code A e)) p (fst x)
      moved w t refl _ = refl
    square : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u)
      (x : El L.U.line (pull δ w) t) →
      res N.U.line f {t} e (apply conversion w {t} refl x) ≡
      apply conversion v {u} refl (res L.U.line (pull-map δ f) {t} e x)
    square {w} {v} f {t} {u} e x = N.equal v u _ _
      (trans (moved w t (path a c) (apply R.conversion w {t} refl x))
        (sym (moved v u (path a c) (apply R.conversion v {u} refl
          (res L.U.line (pull-map δ f) {t} e x)))))

    module Comparison = SquareOf L.rep N.rep conversion O.map commute using (preserves)
    opaque
      unfolding AtPoint.whole
      stable : Preserves conversion L.whole N.whole
      stable = Comparison.preserves {Family.whole F} {Family.whole (F ∘ change δ)} O.uniform
    module Tubes = ChangeTube δ conversion square
    substitute = Tubes.substitute {K = L.whole} {L = N.whole} stable
    new-wall = Tubes.on-restricted-wall {K = L.whole} {L = N.whole} stable
