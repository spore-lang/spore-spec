{-# OPTIONS --safe --without-K #-}

-- A dependent function in w must accept arguments at *every* future
-- cube.  Reindex the operation by precomposition, never by looking
-- for an inverse to the restriction of arguments.
module Cartesian.Kripke where

open import Foundation
open import Cartesian.Faces using (Dim; act-dim; act-assoc; var; end; bound; free; embed; merge; _·_; Cof; Holds; const; at; meet; join;
                                  surface; diagonal; both; either)
open import Cartesian.Uniform
open import Cartesian.Dependent using (Family; Fib; push; Arrow; Boundary; face; lower; sides)
open import Cartesian.Filling using (Box)
open import Cartesian.Container using (IsSet)
open import Cartesian.Coherence using (module Functions)
open import PathRules using (Rules; module Derived)
open Box

private
  variable
    X : Set
    w v : World X

-- Keep the distinguished coordinate together with the base equations.
record AtDim {X} {w v : World X} (t : Coord w) (u : Coord v) : Set where
  constructor at-dim
  field
    arrow : w ⇒ v
    hit : act-dim (ren arrow) t ≡ u
open AtDim public

one : (t : Coord w) → AtDim {w = w} {w} t t
one {w = w} t = at-dim (keep w) (id-dim t)

infixl 6 _∙_
_∙_ : ∀ {X} {w v z : World X} {t : Coord w} {u : Coord v} {k : Coord z} →
      AtDim {w = w} {v} t u → AtDim {w = v} {z} u k → AtDim {w = w} {z} t k
_∙_ {t = t} (at-dim f e) (at-dim g d) = at-dim (chain f g) (join-coord f g {t} e d)

module Category (R : Rules) where
  open Functions R using (module Paths)
  open Derived R using (funext)
  private
    module Shift {U V : Set} (ρ : U → Dim V) {σ : U → Dim V} (p : ∀ a → ρ a ≡ σ a) where
      lift : (t : Dim U) → act-dim ρ t ≡ act-dim σ t
      lift (end _) = refl
      lift (var x) = p x

      chosen = fst (Paths.realize ρ p)
      computes : ∀ t → cong (λ k → act-dim k t) chosen ≡ lift t
      computes (var x) = snd (Paths.realize ρ p) x
      computes (end a) = constant chosen
        where
          constant : ∀ {κ} (q : ρ ≡ κ) → cong (λ k → act-dim k (end a)) q ≡ refl
          constant refl = refl

    exact : ∀ {X} {w v : World X} {t : Coord w} {u : Coord v}
            (f g : AtDim {w = w} {v} t u)
            (p : ∀ a → ren (arrow f) a ≡ ren (arrow g) a) →
            let k = ren (arrow f)
                shift = Shift.lift k p
            in (∀ x → base (arrow f) x ≡ trans (shift (env w x)) (base (arrow g) x)) →
               hit f ≡ trans (shift t) (hit g) → f ≡ g
    exact {w = w} {v} {t} {u} (at-dim (move ρ b) e) (at-dim (move σ c) d) p h j =
      finish (Shift.chosen ρ p)
        (λ x → trans (h x) (cong (λ d → trans d (c x)) (sym (Shift.computes ρ p (env w x)))))
        (trans j (cong (λ d′ → trans d′ d) (sym (Shift.computes ρ p t))))
      where
        finish : (q : ρ ≡ σ) →
                 (∀ x → b x ≡ trans (cong (λ k → act-dim k (env w x)) q) (c x)) →
                 e ≡ trans (cong (λ k → act-dim k t) q) d →
                 at-dim {w = w} {v} {t} {u} (move ρ b) e ≡ at-dim (move σ c) d
        finish refl h j = cong₂ (λ a k → at-dim (move ρ a) k) (funext h) j

    combine : ∀ {T U V : Set} (ρ : T → Dim U) (σ : U → Dim V) (t : Dim T) {u v} →
           act-dim ρ t ≡ u → act-dim σ u ≡ v → act-dim (σ · ρ) t ≡ v
    combine ρ σ t p q = trans (sym (act-assoc σ ρ t)) (trans (cong (act-dim σ) p) q)

  left : ∀ {X} {w v : World X} {t : Coord w} {u : Coord v}
         (f : AtDim {w = w} {v} t u) → one t ∙ f ≡ f
  left {w = w} {v} {t} f = exact _ _ (λ _ → refl)
    (λ x → eq (env w x) (base (arrow f) x)) (eq t (hit f))
    where
      ρ = ren (arrow f)
      eq : ∀ a {b} (p : act-dim ρ a ≡ b) →
           combine var ρ a (id-dim a) p ≡ trans (Shift.lift ρ (λ _ → refl) a) p
      eq (var _) p = refl
      eq (end _) p = refl

  right : ∀ {X} {w v : World X} {t : Coord w} {u : Coord v}
          (f : AtDim {w = w} {v} t u) → f ∙ one u ≡ f
  right {w = w} {v} {t} f = exact _ _ (λ i → id-dim (ρ i))
    (λ x → eq (env w x) (base (arrow f) x)) (eq t (hit f))
    where
      ρ = ren (arrow f)
      eq : ∀ a {b} (p : act-dim ρ a ≡ b) →
           combine ρ var a p (id-dim b) ≡ trans (Shift.lift (var · ρ) (λ i → id-dim (ρ i)) a) p
      eq (var i) refl with ρ i
      ... | end _ = refl
      ... | var _ = refl
      eq (end _) refl = refl

  assoc : ∀ {X} {w v z l : World X} {t : Coord w} {u : Coord v} {h : Coord z} {r : Coord l}
          (f : AtDim {w = w} {v} t u) (g : AtDim {w = v} {z} u h) (k : AtDim {w = z} {l} h r) →
          (f ∙ g) ∙ k ≡ f ∙ (g ∙ k)
  assoc {w = w} {t = t} f g k = exact _ _ paths
    (λ x → eq (env w x) (base (arrow f) x) (base (arrow g) x) (base (arrow k) x))
    (eq t (hit f) (hit g) (hit k))
    where
      ρ = ren (arrow f)
      σ = ren (arrow g)
      τ = ren (arrow k)
      paths = λ i → act-assoc τ σ (ρ i)
      eq : ∀ a {b c d} (p : act-dim ρ a ≡ b) (q : act-dim σ b ≡ c) (r : act-dim τ c ≡ d) →
        combine (σ · ρ) τ a (combine ρ σ a p q) r ≡
        trans (Shift.lift (τ · (σ · ρ)) paths a) (combine ρ (τ · σ) a p (combine σ τ b q r))
      eq (end _) refl refl refl = refl
      eq (var i) refl refl refl with ρ i
      ... | end _ = refl
      ... | var _ = refl

  private
    right-unit : ∀ {V} {a b : Dim V} (p : a ≡ b) → p ≡ trans p refl
    right-unit refl = refl

  under-cap : ∀ {X} (r : Dim X) (w : World X) →
              AtDim {w = generic} {w} (start r generic) (start r w)
  under-cap r w = at-dim (to w) (at-source (to w) r)

  along-cap : ∀ {X} {w v : World X} (r : Dim X) (f : w ⇒ v) →
    under-cap r w ∙ at-dim f (at-source f r) ≡ under-cap r v
  along-cap {w = w} (end _) f = exact _ _ (base f) (λ x → right-unit (base f x)) refl
  along-cap {w = w} (var x) f = exact _ _ (base f) (λ y → right-unit (base f y)) (right-unit (base f x))

  initial-map : ∀ {X} {w v : World X} (f : w ⇒ v) → chain (to w) f ≡ to v
  initial-map f = cong arrow (along-cap (end false) f)

  raise : ∀ {X} (w : World X) (t : Coord w) → AtDim {w = w} {fresh w} t (embed t)
  raise w t = at-dim (FreshName.weaken w) (FreshName.lifted w t)

  forget-fresh : ∀ {X} (w : World X) (t u : Coord w) → AtDim {w = fresh w} {w} (embed t) t
  forget-fresh w t u = at-dim (use u) (specialize-embed t u)

  fresh-round : ∀ {X} (w : World X) (t u : Coord w) → raise w t ∙ forget-fresh w t u ≡ one t
  fresh-round w t u = exact _ _ (λ _ → refl) (λ x → eq (env w x)) (eq t)
    where
      eq : ∀ s → hit (raise w s ∙ forget-fresh w s u) ≡ trans (Shift.lift var (λ _ → refl) s) (id-dim s)
      eq (end _) = refl
      eq (var _) = refl

  -- Lift a substitution under one fresh coordinate. Specializing
  -- the fresh name commutes with this lift as an arrow, including
  -- the proofs for the environment and the target coordinate.
  module Under {X} {w v : World X} (f : w ⇒ v) where
    private
      lifted : Names (fresh w) → Coord (fresh v)
      lifted = merge (λ _ → var (bound tt)) (embed ∘ ren f)

      square : ∀ s {d} → act-dim (ren f) s ≡ d → act-dim lifted (embed s) ≡ embed d
      square (end _) refl = refl
      square (var _) refl = refl

    lift-map : fresh w ⇒ fresh v
    lift-map = move lifted (λ x → square (env w x) (base f x))

    over : ∀ {t u} → act-dim (ren f) t ≡ u →
           AtDim {w = fresh w} {fresh v} (embed t) (embed u)
    over {t} e = at-dim lift-map (square t e)

    weaken : ∀ {t u} (e : act-dim (ren f) t ≡ u) →
      raise w t ∙ over {t} e ≡ at-dim {t = t} f e ∙ raise v u
    weaken {t} e = exact _ _ paths (λ x → eq (env w x) (base f x)) (eq t e)
      where
        a = ren (FreshName.weaken w)
        b = ren (FreshName.weaken v)
        paths : ∀ i → (lifted · a) i ≡ (b · ren f) i
        paths i = sym (FreshName.lifted v (ren f i))

        eq : ∀ s {d} (p : act-dim (ren f) s ≡ d) →
          combine a lifted s (FreshName.lifted w s) (square s p) ≡
          trans (Shift.lift (lifted · a) paths s) (combine (ren f) b s p (FreshName.lifted v d))
        eq (end _) refl = refl
        eq (var i) refl with ren f i
        ... | end _ = refl
        ... | var _ = refl

    commute : ∀ {t u} (e : act-dim (ren f) t ≡ u) →
      at-dim {w = fresh w} {w} {var (bound tt)} {t} (use t) refl ∙ at-dim f e ≡
      at-dim {u = var (bound tt)} lift-map refl ∙ at-dim (use u) refl
    commute {t} {u} e = exact _ _ paths (λ x → eq (env w x) (base f x)) (right-unit e)
      where
        a = ren (use {w = w} t)
        b = ren (use {w = v} u)
        paths : ∀ i → (ren f · a) i ≡ (b · lifted) i
        paths (bound _) = e
        paths (free i) = sym (specialize-embed (ren f i) u)

        eq : ∀ s {d} (p : act-dim (ren f) s ≡ d) →
          combine a (ren f) (embed s) (specialize-embed s t) p ≡
          trans (Shift.lift (ren f · a) paths (embed s)) (combine lifted b (embed s) (square s p) (specialize-embed d u))
        eq (end _) refl = refl
        eq (var i) refl with ren f i
        ... | end _ = refl
        ... | var _ = refl

  -- Base change is a functor on substitutions with a selected
  -- coordinate, without any assumption about the type of names.
  module Reindex {X Y} (δ : X → Dim Y) where
    unit-map : ∀ w → base (pull-map δ (keep w)) ≡ base (keep (pull δ w))
    unit-map w = funext λ x → test-at (δ x)
      where
        test-at : ∀ t → at-source (keep w) t ≡ id-dim (start t w)
        test-at (end _) = refl
        test-at (var _) = refl

    comp-map : ∀ {w v z} (f : w ⇒ v) (g : v ⇒ z) →
               base (chain (pull-map δ f) (pull-map δ g)) ≡ base (pull-map δ (chain f g))
    comp-map {w} f g = funext λ x → test-at (δ x)
      where
        test-at : ∀ t → join-coord f g {start t w} (at-source f t) (at-source g t) ≡ at-source (chain f g) t
        test-at (end _) = refl
        test-at (var _) = refl

    pull-dim : ∀ {w v : World Y} {t : Coord w} {u : Coord v} →
               AtDim {w = w} {v} t u → AtDim {w = pull δ w} {pull δ v} t u
    pull-dim (at-dim f e) = at-dim (pull-map δ f) e

    compose : ∀ {w v z : World Y} {t : Coord w} {u : Coord v} {l : Coord z}
              (f : AtDim {w = w} {v} t u) (g : AtDim {w = v} {z} u l) →
              pull-dim f ∙ pull-dim g ≡ pull-dim (f ∙ g)
    compose {t = t} (at-dim f e) (at-dim g p) =
      cong (λ b → at-dim (move _ b) (join-coord f g {t} e p)) (comp-map f g)

    keeps : ∀ w → pull-map δ (keep w) ≡ keep (pull δ w)
    keeps w = cong (move var) (unit-map w)

    chains : ∀ {w v z} (f : w ⇒ v) (g : v ⇒ z) →
             chain (pull-map δ f) (pull-map δ g) ≡ pull-map δ (chain f g)
    chains f g = cong (move _) (comp-map f g)

    identity : ∀ (w : World Y) (t : Coord w) → pull-dim (one {w = w} t) ≡ one {w = pull δ w} t
    identity w t = cong (λ b → at-dim (move var b) (id-dim t)) (unit-map w)

  -- A section of a line is determined by the cell with one
  -- extra name. Keep the base and coordinate proofs in this
  -- calculation, even for higher types of names.
  module Generic (X : Set) where
    source-world : World X
    source-world = fresh generic
    axis : Coord source-world
    axis = var (bound tt)

    See : (w : World X) → Coord w → Set
    See w t = AtDim {w = source-world} {w} axis t

    view : ∀ w t → See w t
    view w t = at-dim (move (merge (λ _ → t) (env w)) (λ _ → refl)) refl

    unique : ∀ w t (f : See w t) → f ≡ view w t
    unique w t f = exact f (view w t)
      (λ { (bound _) → hit f ; (free i) → base (arrow f) i })
      (λ x → right-unit (base (arrow f) x)) (right-unit (hit f))

    module AtCell {i} {A : Line X i} (laws : Laws A) (z : El A source-world axis) where
      cell : ∀ w t → El A w t
      cell w t = res A (arrow (view w t)) {axis} refl z

      carries : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u) →
                res A f e (cell w t) ≡ cell v u
      carries {w} {v} f {t} {u} e = trans (comp laws (arrow (view w t)) f {axis} refl e z)
        (cong (λ (m : See v u) → res A (arrow m) (hit m) z)
              (unique v u (view w t ∙ at-dim f e)))

-- Representation only concerns abstraction, application and equality.
-- No operation here takes a box or mentions a dimension filler.
record Operation {X i j} {A : Line X i} (B : Family A j) : Set (lsuc (i ⊔ j)) where
  field
    run : ∀ w t → Arrow B w t
    runs : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u)
           {x y} (p : res A f e x ≡ y) →
           push B f e p (run w t x) ≡ run v u y
open Operation public

-- Only the ordinary representation of dependent functions is needed.
-- In particular this interface has no Kan operation. Separation uses
-- all future arguments, including ones not in the image of restriction.
record Product {X i j} {A : Line X i} (B : Family A j) (k : Level) : Set (lsuc (i ⊔ j ⊔ k)) where
  field
    obj : Line X k
    laws : Laws obj
    call : ∀ w t → El obj w t → Arrow B w t
    commutes : ∀ {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u)
               (a : El obj w t) {x y} (p : res A f e x ≡ y) →
               push B f e p (call w t a x) ≡ call v u (res obj f e a) y
    abstract-op : (g : Operation B) → ∀ w t → El obj w t
    beta : ∀ g {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u) x →
           call v u (res obj f e (abstract-op g w t)) x ≡ run g v u x
    separate : ∀ {w t} {a b : El obj w t} →
               (∀ {v} (f : w ⇒ v) {u} (e : act-dim (ren f) t ≡ u) x →
                call v u (res obj f e a) x ≡ call v u (res obj f e b) x) → a ≡ b

  current : ∀ g w t x → call w t (abstract-op g w t) x ≡ run g w t x
  current g w t x = trans (sym (cong (λ a → call w t a x) (unit laws w t (abstract-op g w t))))
                           (beta g (keep w) (id-dim t) x)

  restrict-op : ∀ g {w v} (f : w ⇒ v) {t u} (e : act-dim (ren f) t ≡ u) →
                res obj f e (abstract-op g w t) ≡ abstract-op g v u
  restrict-op g f {t} e = separate λ h d x →
    trans (cong (λ a → call _ _ a x) (comp laws f h e d (abstract-op g _ t)))
      (trans (beta g (chain f h) (join-coord f h {t} e d) x) (sym (beta g h d x)))

  boundary : ∀ {r φ} → Tube obj r φ → Boundary B r φ
  cap (face (boundary b) w) = call w _ (cap (box b w))
  wall (face (boundary b) w) t h = call w t (wall (box b w) t h)
  attach (face (boundary b) w) h = cong (call w _) (attach (box b w) h)
  agree (face (boundary b) w) t h k′ = cong (call w t) (agree (box b w) t h k′)
  lower (boundary {r} b) {w} f {y = y} p =
    trans (commutes f (at-source f r) (cap (box b w)) p)
          (cong (λ a → call _ _ a y) (base-res b f))
  sides (boundary b) {w} f {t} e {y = y} p h l =
    trans (commutes f e (wall (box b w) t h) p)
          (cong (λ a → call _ _ a y) (wall-res b f e h l))

carry : (f : w ⇒ v) (φ : Cof X) → Side φ w → Side φ v
carry {w = w} {v} f (surface a) = take a
  where
    take : ∀ b → Holds b (env w) → Holds b (env v)
    take (const true) _ = tt
    take (const false) ()
    take (at x _) p = trans (sym (base f x)) (cong (act-dim (ren f)) p)
    take (meet a b) (p , q) = take a p , take b q
    take (join a b) (inl p) = inl (take a p)
    take (join a b) (inr q) = inr (take b q)
carry f (diagonal r s) p = trans (sym (at-source f r))
                                  (trans (cong (act-dim (ren f)) p) (at-source f s))
carry f (both a b) (p , q) = carry f a p , carry f b q
carry f (either a b) (inl p) = inl (carry f a p)
carry f (either a b) (inr q) = inr (carry f b q)

record Solution {X i j} {A : Line X i} {B : Family A j} {r φ}
                (b : Boundary B r φ) : Set (lsuc (i ⊔ j)) where
  field
    op : Operation B
    initial : ∀ w x → run op w (start r w) x ≡ cap (face b w) x
    lateral : ∀ w t h x → run op w t x ≡ wall (face b w) t h x
open Solution public

module Assemble {X i j k} {A : Line X i} {B : Family A j} (P : Product B k)
                (solve : ∀ {r φ} (b : Boundary B r φ) → Solution b) where
  open Product P

  module Given {r φ} (b : Tube obj r φ) where
    d = solve (boundary b)

    start-at : ∀ {w v} (f : w ⇒ v) {u} (e : act-dim (ren f) (start r w) ≡ u) x →
               run (op d) v u x ≡ call v u (res obj f e (cap (box b w))) x
    start-at {w} {v} f = at-point (at-source f r) (base-res b f) (initial d v)
      where
        at-point : ∀ {t} (e : act-dim (ren f) (start r w) ≡ t) {a : El obj v t} →
                   res obj f e (cap (box b w)) ≡ a →
                   (∀ x → run (op d) v t x ≡ call v t a x) →
                   ∀ {u} (p : act-dim (ren f) (start r w) ≡ u) x →
                   run (op d) v u x ≡ call v u (res obj f p (cap (box b w))) x
        at-point refl refl h refl = h

    result : Filler b
    fill result = abstract-op (op d)
    same result w = separate λ f e x → trans (beta (op d) f e x) (start-at f e x)
    on-wall result w t h = separate λ {v} f {u} e x →
      let l = carry f φ h
      in trans (beta (op d) f e x) (trans (lateral d v u l x)
         (cong (λ a → call v u a x) (sym (wall-res b f e h l))))
    natural result = restrict-op (op d)

  kan : Kan obj
  kan = Given.result

-- Concrete exponential in cubical sets. The set condition below
-- concerns equality of representatives at a fixed cube, not paths
-- of the represented cubical type.
module Maps (R : Rules) {X i j} {A : Line X i} (B : Family A j) where
  open Category R
  open Derived R using (funext)
  private
    level = lsuc lzero ⊔ i ⊔ j

  Raw : (w : World X) → Coord w → Set level
  Raw w t = (v : World X) (u : Coord v) → AtDim {w = w} {v} t u → Arrow B v u

  Natural : ∀ {w t} → Raw w t → Set level
  Natural {w} {t} g = ∀ v u (f : AtDim {w = w} {v} t u) z l
                        (k : AtDim {w = v} {z} u l) x y (p : res A (arrow k) (hit k) x ≡ y) →
    push B (arrow k) (hit k) p (g v u f x) ≡ g z l (f ∙ k) y

  functions : Line X level
  El functions w t = Σ (Raw w t) Natural
  fst (res functions f e g) v u h = fst g v u (at-dim f e ∙ h)
  snd (res functions f e g) v u h z l k x y p =
    trans (snd g v u (at-dim f e ∙ h) z l k x y p) (cong (λ m → fst g z l m y) (assoc (at-dim f e) h k))

  Unique : Set level
  Unique = ∀ w t (g : Raw w t) (p q : Natural g) → p ≡ q

  sets : (∀ w t x → IsSet (Fib B w t x)) → Unique
  sets s w t g p q = funext λ v → funext λ u → funext λ f → funext λ z →
    funext λ l → funext λ k → funext λ x → funext λ y → funext λ e → s z l y _ _

  module Represent (unique : Unique) where
    ext : ∀ {w t} {g h : El functions w t} →
          (∀ v u f x → fst g v u f x ≡ fst h v u f x) → g ≡ h
    ext {w} {t} {g} {h} e = combine (funext λ v → funext λ u → funext λ f → funext (e v u f))
      where
        combine : ∀ {a b : Raw w t} {p : Natural a} {q : Natural b} →
                  a ≡ b → (a , p) ≡ (b , q)
        combine {a} {p = p} {q} refl = cong (a ,_) (unique w t a p q)

    structure : Laws functions
    unit structure w t g = ext λ v u f x → cong (λ k → fst g v u k x) (left f)
    comp structure f g e d h = ext λ v u k x →
      cong (λ m → fst h v u m x) (sym (assoc (at-dim f e) (at-dim g d) k))

    represent : Product B level
    Product.obj represent = functions
    Product.laws represent = structure
    Product.call represent w t g = fst g w t (one t)
    Product.commutes represent {w} {v} f {t} {u} p′ g {x} {y} p =
      trans (snd g w t (one t) v u k x y p)
        (cong (λ m → fst g v u m y) (trans (left k) (sym (right k))))
      where k = at-dim f p′
    fst (Product.abstract-op represent g w t) v u k = run g v u
    snd (Product.abstract-op represent g w t) v u k z l h x y p = runs g (arrow h) (hit h) p
    Product.beta represent g f e x = refl
    Product.separate represent {a = a} {b} h = ext λ v u f x →
      trans (sym (cong (λ k → fst a v u k x) (right f)))
            (trans (h (arrow f) (hit f) x) (cong (λ k → fst b v u k x) (right f)))
