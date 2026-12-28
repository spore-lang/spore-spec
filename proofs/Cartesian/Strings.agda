{-# OPTIONS --safe --without-K #-}

-- A cubical presentation of coherent cones. The first leg selects
-- a future point. Each subsequent leg adds one independent interval.
-- The interval names here are probes, separate from the filling axis.
module Cartesian.Strings where

open import Foundation
open import Cartesian.Faces using (Dim; end; var; act-dim; _·_; merge; _+ᵈ_; bound; free)
open import Cartesian.Descent
import Cartesian.Container
import Cartesian.Uniform
open import PathRules using (Rules; module Derived)

record Base (i k : Level) : Set (lsuc (i ⊔ k)) where
  infixl 7 _∙_
  field
    Point : Set i
    Hom : Point → Point → Set k
    unit : ∀ x → Hom x x
    _∙_ : ∀ {x y z} → Hom x y → Hom y z → Hom x z
    left : ∀ {x y} (f : Hom x y) → unit x ∙ f ≡ f
    right : ∀ {x y} (f : Hom x y) → f ∙ unit y ≡ f
    assoc : ∀ {x y z w} (f : Hom x y) (g : Hom y z) (h : Hom z w) →
            (f ∙ g) ∙ h ≡ f ∙ (g ∙ h)

module Chains {i k} (C : Base i k) where
  open Base C
  private
    variable
      U V W : Set
      a b c x y z : Point

  data String (V : Set) (x : Point) : Point → Set (i ⊔ k) where
    last : Hom x y → String V x y
    more : Hom x y → Dim V → String V y z → String V x z

  whole : String V x z → Hom x z
  whole (last f) = f
  whole (more f r p) = f ∙ whole p

  pre : Hom a x → String V x z → String V a z
  pre u (last f) = last (u ∙ f)
  pre u (more f r p) = more (u ∙ f) r p

  pre-id : (p : String V a z) → pre (unit a) p ≡ p
  pre-id (last f) = cong last (left f)
  pre-id (more f r p) = cong (λ h → more h r p) (left f)

  pre-comp : (u : Hom a b) (v : Hom b c) (p : String V c z) → pre (u ∙ v) p ≡ pre u (pre v p)
  pre-comp u v (last f) = cong last (assoc u v f)
  pre-comp u v (more f r p) = cong (λ h → more h r p) (assoc u v f)

  rename : (V → Dim W) → String V x z → String W x z
  rename σ (last f) = last f
  rename σ (more f r p) = more f (act-dim σ r) (rename σ p)

  rename-pre : (σ : V → Dim W) (u : Hom a b) (p : String V b z) →
               rename σ (pre u p) ≡ pre u (rename σ p)
  rename-pre σ u (last f) = refl
  rename-pre σ u (more f r p) = refl

  -- At zero skip the vertex. At one stop there, transporting
  -- the answer along the whole remaining suffix. Under a prefix
  -- the same rule applies at any later position.
  data FaceOf {V : Set} : ∀ {a y z} → String V a z → String V a y → Hom y z → Set (i ⊔ k) where
    skip : (f : Hom a b) (p : String V b z) →
           FaceOf (more f (end false) p) (pre f p) (unit z)
    stop : (f : Hom a b) (p : String V b z) →
           FaceOf (more f (end true) p) (last f) (whole p)
    under : ∀ (f : Hom a b) r {p : String V b z} {q : String V b y} {h} →
            FaceOf p q h → FaceOf (more f r p) (more f r q) h

  pre-face : ∀ (u : Hom a b) {p : String V b z} {q : String V b y} {h} →
             FaceOf p q h → FaceOf (pre u p) (pre u q) h
  pre-face u (skip f p) = subst (λ q → FaceOf (more (u ∙ f) (end false) p) q _)
                                (pre-comp u f p) (skip (u ∙ f) p)
  pre-face u (stop f p) = stop (u ∙ f) p
  pre-face u (under f r d) = under (u ∙ f) r d

  module Over (U : Set) where
    record Cell (a : Point) : Set (lsuc lzero ⊔ i ⊔ k) where
      constructor cell
      field
        names : Set
        env : U → Dim names
        tip : Point
        steps : String names a tip
    open Cell public

    data Link (a : Point) : Cell a → Cell a → Set (lsuc lzero ⊔ i ⊔ k) where
      probe : (d : Cell a) (σ : names d → Dim V) →
              Link a d (cell V (σ · env d) (tip d) (rename σ (steps d)))
      side : ∀ ρ {p : String V a z} {q : String V a y} h →
             FaceOf p q h → Link a (cell V ρ z p) (cell V ρ y q)

    shape : Point → Graph (lsuc lzero ⊔ i ⊔ k)
    Vertex (shape a) = Cell a
    Edge (shape a) = Link a

    prepend : Hom a b → Cell b → Cell a
    prepend u (cell V ρ y p) = cell V ρ y (pre u p)

    vertex : (a : Point) → Cell a
    vertex a = cell U var a (last (unit a))

    module Connect (R : Rules) (a : Point) {T : Set} (tag : Cell a → T)
                   (edge : ∀ {x y} → Link a x y → tag x ≡ tag y) where
      open Derived R using (funext)
      -- All substitutions of one auxiliary coordinate have the
      -- same tag, even when a name is identified with an old name.
      module Vary {V b z} (ρ : U → Dim V) (f : Hom a b) (p : String V b z) where
        weaken : V → Dim (⊤ +ᵈ V)
        weaken x = var (free x)
        big = cell (⊤ +ᵈ V) (weaken · ρ) z (more f (var (bound tt)) (rename weaken p))

        test : ∀ r → tag big ≡ tag (cell V ρ z (more f r p))
        test r = trans (edge (probe big σ)) (cong tag
          (cong₂ (λ s q → cell V s z (more f r q)) (funext λ x → cancel (ρ x)) (back p)))
          where
            σ = merge (λ _ → r) var
            cancel : ∀ d → act-dim σ (act-dim weaken d) ≡ d
            cancel (var _) = refl
            cancel (end _) = refl
            back : ∀ {x y} (q : String V x y) → rename σ (rename weaken q) ≡ q
            back (last _) = refl
            back (more h s q) = cong₂ (more h) (cancel s) (back q)

        collapse : ∀ r → tag (cell V ρ z (more f r p)) ≡ tag (cell V ρ b (last f))
        collapse r = trans (sym (test r)) (trans (test (end true)) (edge (side ρ _ (stop f p))))

      singleton : ∀ {V b} (ρ : U → Dim V) (f : Hom a b) →
                  tag (cell V ρ b (last f)) ≡ tag (vertex a)
      singleton {V} {b} ρ f =
        trans (cong (λ h → tag (cell V ρ b (last h))) (sym (left f)))
          (trans (sym (edge (side ρ _ (skip (unit a) (last f)))))
            (trans (Vary.collapse ρ (unit a) (last f) (end false)) (sym (edge (probe (vertex a) ρ)))))

      same : ∀ d → tag d ≡ tag (vertex a)
      same (cell _ ρ _ (last f)) = singleton ρ f
      same (cell _ ρ _ (more f r p)) = trans (Vary.collapse ρ f p r) (singleton ρ f)

    connected : (R : Rules) (a : Point) → Connected (shape a)
    root (connected R a) = vertex a
    join (connected R a) = Connect.same R a

-- Set-valued cells can present a space with nontrivial loops.
-- Its maps in the two directions must commute. No operation fills
-- a box or supplies higher comparisons in this input.
record Cells {i k} (C : Base i k) (j : Level) : Set (lsuc lzero ⊔ i ⊔ k ⊔ lsuc j) where
  open Base C
  field
    Value : Set → Point → Set j
    small : ∀ V x → Cartesian.Container.IsSet (Value V x)
    act : ∀ {V x y} → Hom x y → Value V x → Value V y
    cube : ∀ {V W x} → (V → Dim W) → Value V x → Value W x
    unchanged : ∀ {V x} (a : Value V x) → act (unit x) a ≡ a
    twice : ∀ {V x y z} (f : Hom x y) (g : Hom y z) (a : Value V x) →
            act g (act f a) ≡ act (f ∙ g) a
    constant : ∀ {V x} (a : Value V x) → cube var a ≡ a
    substitute : ∀ {V W Z x} (σ : V → Dim W) (τ : W → Dim Z) (a : Value V x) →
                 cube τ (cube σ a) ≡ cube (τ · σ) a
    natural : ∀ {V W x y} (σ : V → Dim W) (f : Hom x y) (a : Value V x) →
              cube σ (act f a) ≡ act f (cube σ a)

module Resolve (R : Rules) {i k j} {C : Base i k} (B : Cells C j) (U : Set) where
  open Base C
  open Cells B
  open Chains C
  open Over U
  private
    variable
      a b c : Point

  diagram : (a : Point) → Diagram (shape a) j
  Obj (diagram a) d = Value (names d) (tip d)
  Face (diagram a) (probe {V = V} d σ) = Value V (tip d)
  Face (diagram a) (side {V = V} {z = z} ρ h e) = Value V z
  out (diagram a) (probe d σ) = cube σ
  into (diagram a) (probe d σ) = id
  out (diagram a) (side ρ h e) = id
  into (diagram a) (side ρ h e) = act h

  concrete : ∀ a → Concrete (diagram a)
  objects (concrete a) d = small _ _
  faces (concrete a) (probe d σ) = small _ _
  faces (concrete a) (side ρ h e) = small _ _

  Code : Point → Set (lsuc lzero ⊔ i ⊔ k ⊔ j)
  Code a = Limit (diagram a)
  module E (a : Point) = Sets.For R (concrete a)

  value : Code a → Value U a
  value {a} g = fst g (vertex a)

  restrict : Hom a b → Code a → Code b
  fst (restrict f g) d = fst g (prepend f d)
  snd (restrict f g) d _ (probe .d σ) =
    trans (snd g _ _ (probe (prepend f d) σ))
      (cong (λ p → fst g (cell _ (σ · env d) (tip d) p)) (rename-pre σ f (steps d)))
  snd (restrict f g) _ _ (side ρ h e) = snd g _ _ (side ρ h (pre-face f e))

  identity : ∀ {a} (g : Code a) → restrict (unit a) g ≡ g
  identity {a} g = E.ext a {restrict (unit a) g} {g} λ d →
    cong (λ p → fst g (cell _ (env d) (tip d) p)) (pre-id (steps d))

  composite : ∀ (f : Hom a b) (h : Hom b c) (g : Code a) →
              restrict h (restrict f g) ≡ restrict (f ∙ h) g
  composite {c = c} f h g = E.ext c {restrict h (restrict f g)} {restrict (f ∙ h) g} λ d →
    cong (λ p → fst g (cell _ (env d) (tip d) p)) (sym (pre-comp f h (steps d)))

  private
    pre-whole : ∀ {V} (f : Hom a b) (p : String V b c) → whole (pre f p) ≡ f ∙ whole p
    pre-whole f (last _) = refl
    pre-whole f (more g r q) = assoc f g (whole q)

    renamed : ∀ {V W} (σ : V → Dim W) (p : String V a b) → whole (rename σ p) ≡ whole p
    renamed σ (last _) = refl
    renamed σ (more f _ q) = cong (f ∙_) (renamed σ q)

    face-whole : ∀ {V} {p : String V a c} {q : String V a b} {h} →
                 FaceOf p q h → whole p ≡ whole q ∙ h
    face-whole (skip f p) = trans (sym (pre-whole f p)) (sym (right _))
    face-whole (stop f p) = refl
    face-whole (under f r e) = trans (cong (f ∙_) (face-whole e)) (sym (assoc f _ _))

  -- A strict value gives all its simplices, with no list of
  -- comparison witnesses as input.
  embed : Value U a → Code a
  fst (embed x) d = act (whole (steps d)) (cube (env d) x)
  snd (embed x) d _ (probe .d σ) =
    trans (natural σ (whole (steps d)) (cube (env d) x))
      (cong₂ act (sym (renamed σ (steps d))) (substitute (env d) σ x))
  snd (embed x) _ _ (side ρ {q = q} h e) =
    trans (cong (λ f → act f (cube ρ x)) (face-whole e)) (sym (twice (whole q) h (cube ρ x)))

  beta : ∀ (x : Value U a) → value (embed x) ≡ x
  beta x = trans (unchanged (cube var x)) (constant x)

  embeds : ∀ (f : Hom a b) (x : Value U a) → restrict f (embed x) ≡ embed (act f x)
  embeds {b = b} f x = E.ext b {restrict f (embed x)} {embed (act f x)} λ d →
    let y = cube (env d) x
        p = steps d in
    trans (cong (λ h → act h y) (pre-whole f p))
      (trans (sym (twice f (whole p) y)) (cong (act (whole p)) (sym (natural (env d) f x))))

-- Objectwise deformation, not a natural contraction of the whole
-- space of sections. Prepending the identity adds one extra probe.
module Deform (R : Rules) {i k j} {C : Base i k} (B : Cells C j) (U : Set) (a : Base.Point C) where
  open Base C
  open Cells B
  open Chains C
  open Over U
  open Resolve R B U
  module Big = Resolve R B (⊤ +ᵈ U)
  module W = Over (⊤ +ᵈ U)

  path : Code a → Big.Code a
  fst (path g) (W.cell V ρ z p) = fst g (cell V (ρ ∘ free) z (more (unit a) (ρ (bound tt)) p))
  snd (path g) (W.cell V ρ z p) _ (W.probe _ σ) =
    snd g _ _ (probe (cell V (ρ ∘ free) z (more (unit a) (ρ (bound tt)) p)) σ)
  snd (path g) _ _ (W.side ρ h e) = snd g _ _ (side (ρ ∘ free) h (under (unit a) (ρ (bound tt)) e))

  end-at : Bool → Big.Code a → Code a
  fst (end-at b g) (cell V ρ z p) = fst g (W.cell V (merge (λ _ → end b) ρ) z p)
  snd (end-at b g) (cell V ρ z p) _ (probe _ σ) =
    trans (snd g _ _ (W.probe (W.cell V (merge (λ _ → end b) ρ) z p) σ))
      (cong (λ e → fst g (W.cell _ e z (rename σ p))) (Derived.funext R λ where
        (bound _) → refl
        (free _) → refl))
  snd (end-at b g) _ _ (side ρ h e) = snd g _ _ (W.side (merge (λ _ → end b) ρ) h e)

  start : ∀ g → end-at false (path g) ≡ g
  start g = E.ext a {end-at false (path g)} {g} λ d →
    trans (snd g _ _ (side (env d) _ (skip (unit a) (steps d))))
      (trans (unchanged _) (cong (λ p → fst g (cell _ (env d) (tip d) p)) (pre-id (steps d))))

  finish : ∀ g → end-at true (path g) ≡ embed (value g)
  finish g = E.ext a {end-at true (path g)} {embed (value g)} λ d →
    trans (snd g _ _ (side (env d) _ (stop (unit a) (steps d))))
          (cong (act (whole (steps d))) (sym (snd g _ _ (probe (vertex a) (env d)))))

-- The codes at different test cubes form a single cubical diagram,
-- including contractions. Reprobing and extending the first leg
-- commute even when both maps identify coordinates.
module Probes (R : Rules) {i k j} {C : Base i k} (B : Cells C j) where
  open Base C
  open Chains C
  open Derived R using (funext)
  module D = Resolve R B
  private
    variable
      V W Z : Set
      a b : Point

  change : (V → Dim W) → D.Code V a → D.Code W a
  fst (change {V} {W} σ g) (Over.cell N ρ y p) = fst g (Over.cell N (ρ · σ) y p)
  snd (change {V} {W} σ g) (Over.cell N ρ y p) _ (Over.probe _ τ) =
    trans (snd g _ _ (Over.probe (Over.cell N (ρ · σ) y p) τ))
      (cong (λ e → fst g (Over.cell _ e y (rename τ p)))
        (funext λ x → Cartesian.Faces.act-assoc τ ρ (σ x)))
  snd (change {V} {W} σ g) _ _ (Over.side ρ h e) = snd g _ _ (Over.side (ρ · σ) h e)

  resolved : Cells C (lsuc lzero ⊔ i ⊔ k ⊔ j)
  Cells.Value resolved = D.Code
  Cells.small resolved = D.E.small
  Cells.act resolved {V} = D.restrict V
  Cells.cube resolved = change
  Cells.unchanged resolved {V} = D.identity V
  Cells.twice resolved {V} = D.composite V
  Cells.constant resolved {V} {x} g = D.E.ext V x {change var g} {g} λ d → refl
  Cells.substitute resolved {V} {W} {Z} {x} σ τ g =
    D.E.ext Z x {change τ (change σ g)} {change (τ · σ) g} λ d →
      let ρ = Over.env d in
      cong (λ e → fst g (Over.cell _ e (Over.tip d) (Over.steps d)))
        (funext λ v → sym (Cartesian.Faces.act-assoc ρ τ (σ v)))
  Cells.natural resolved {V} {W} {x} {y} σ f g =
    D.E.ext W y {change σ (D.restrict V f g)} {D.restrict W f (change σ g)} λ d → refl

  section : (σ : V → Dim W) (x : Cells.Value B V a) →
            change σ (D.embed V x) ≡ D.embed W (Cells.cube B σ x)
  section {V} {W} {a} σ x =
    D.E.ext W a {change σ (D.embed V x)} {D.embed W (Cells.cube B σ x)} λ d →
      cong (Cells.act B (whole (Over.steps d))) (sym (Cells.substitute B σ (Over.env d) x))

  project : (σ : V → Dim W) (g : D.Code V a) →
            Cells.cube B σ (D.value V g) ≡ D.value W (change σ g)
  project {V} {W} {a} σ g =
    trans (snd g _ _ (Over.probe (Over.vertex V a) σ))
      (cong (λ e → fst g (Over.cell W e a (last (unit a)))) (funext λ x → sym (Cartesian.Uniform.id-dim (σ x))))
