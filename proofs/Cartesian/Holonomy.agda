{-# OPTIONS --safe --without-K #-}

-- The collision, with an explicit cubical space of loops. A cube
-- labels each oriented edge between vertices by an element of Z/2.
-- The label of a composite is the sum of the two labels.
module Cartesian.Holonomy where

open import Foundation
open import Cartesian.Faces using (Dim; var; end; act-dim; bound; surface; const)
open import Cartesian.Bits using (bits-set)
open import Cartesian.Container using (IsSet; pair-set; module SetRules)
open import Cartesian.Strings using (Base; Cells; module Chains; module Resolve)
open import Cartesian.Transition using (_≤_; idle; unique; state; advance; at-zero; laws; transport; act)
open import Cartesian.Collision using (domain; A; Args; empty; collision; merged)
open import Cartesian.Context
open import Cartesian.Uniform
open import Cartesian.Dependent using (push)
open import Cartesian.Filling using (Box)
open import Cartesian.Kripke using (Operation; run; runs)
open import Cartesian.Guarded using (cut; module Model)
open import Cartesian.CoherentArrow using (Chart; index; along; stays; joins; module Build)
open import Task.Tree using (∅)
open import PathRules using (Rules; module Derived)
open Box

private
  variable
    V W : Set
    a b c : Bool

follow : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
follow {false} _ _ = tt
follow {true} {true} _ h = h

walking : Base lzero lzero
Base.Point walking = Bool
Base.Hom walking = _≤_
Base.unit walking = idle
Base._∙_ walking {x} {y} {z} = follow {x} {y} {z}
Base.left walking {x} {y} f = unique {x} {y} _ _
Base.right walking {x} {y} f = unique {x} {y} _ _
Base.assoc walking {x} {w = w} f g h = unique {x} {w} _ _

phase : Chart (laws domain at-zero) walking
index phase a = state at-zero (cube a)
along phase f = advance at-zero (map-w f)
stays phase a = unique {index phase a} {index phase a} _ _
joins phase {a} {b} {c} f g = unique {index phase a} {index phase c} _ _

infixl 6 _⊕_
_⊕_ : Bool → Bool → Bool
false ⊕ y = y
true ⊕ false = true
true ⊕ true = false

cancel : ∀ x y z → (x ⊕ y) ⊕ (y ⊕ z) ≡ x ⊕ z
cancel false false z = refl
cancel false true false = refl
cancel false true true = refl
cancel true false z = refl
cancel true true false = refl
cancel true true true = refl

diagonal : ∀ x → x ⊕ x ≡ false
diagonal false = refl
diagonal true = refl

Vertices : Set → Set
Vertices V = V → Bool

read : Dim V → Vertices V → Bool
read (var x) u = u x
read (end b) u = b

pull-vertex : (V → Dim W) → Vertices W → Vertices V
pull-vertex σ u x = read (σ x) u

read-after : ∀ (σ : V → Dim W) r u → read (act-dim σ r) u ≡ read r (pull-vertex σ u)
read-after σ (var x) u = refl
read-after σ (end b) u = refl

module Space (R : Rules) where
  open Derived R using (funext)
  open SetRules R

  Labels : Set → Set
  Labels V = Vertices V → Vertices V → Bool

  Law : ∀ {V} → Bool → Labels V → Set
  Law s f = (∀ u v w → f u v ⊕ f v w ≡ f u w) × (s ≡ false → ∀ u v → f u v ≡ false)

  Y : Set → Bool → Set
  Y V s = Σ (Labels V) (Law s)

  law-prop : ∀ {V s} {f : Labels V} (p q : Law s f) → p ≡ q
  law-prop p q = cong₂ _,_ (funext λ u → funext λ v → funext λ w → bits-set _ _)
                            (funext λ e → funext λ u → funext λ v → bits-set _ _)

  ext : ∀ {V s} {x y : Y V s} → (∀ u v → fst x u v ≡ fst y u v) → x ≡ y
  ext {x = x} {y} h = pack x y (funext λ u → funext (h u))
    where
      pack : ∀ {V s} (x y : Y V s) → fst x ≡ fst y → x ≡ y
      pack (x , p) (.x , q) refl = cong (x ,_) (law-prop p q)

  earlier : a ≤ b → b ≡ false → a ≡ false
  earlier {false} _ _ = refl
  earlier {true} {false} ()

  B : Cells walking lzero
  Cells.Value B = Y
  Cells.small B V s = pair-set (pi λ _ → pi λ _ → bits-set) (λ _ → prop law-prop)
  fst (Cells.act B f d) = fst d
  fst (snd (Cells.act B f d)) = fst (snd d)
  snd (snd (Cells.act B {x = x} {y} f d)) p = snd (snd d) (earlier {x} {y} f p)
  fst (Cells.cube B σ d) u v = fst d (pull-vertex σ u) (pull-vertex σ v)
  fst (snd (Cells.cube B σ d)) u v w =
    fst (snd d) (pull-vertex σ u) (pull-vertex σ v) (pull-vertex σ w)
  snd (snd (Cells.cube B σ d)) p u v = snd (snd d) p (pull-vertex σ u) (pull-vertex σ v)
  Cells.unchanged B d = ext λ u v → refl
  Cells.twice B f g d = ext λ u v → refl
  Cells.constant B d = ext λ u v → refl
  Cells.substitute B σ τ d = ext λ u v → cong₂ (fst d)
    (funext λ x → sym (read-after τ (σ x) u)) (funext λ x → sym (read-after τ (σ x) v))
  Cells.natural B σ f d = ext λ u v → refl

  open Chains walking
  -- Read the first selected vertex, defaulting to the last.
  choose : Bool → Bool → Bool → Bool
  choose true s t = s
  choose false s t = t

  label : String V a b → Vertices V → Bool
  label {b = b} (last _) u = b
  label (more {y = y} f r p) u = choose (read r u) y (label p u)

  through : ∀ {V a b c} (h : a ≤ b) (p : String V b c) u →
            label (pre {a = a} h p) u ≡ label p u
  through h (last _) u = refl
  through h (more _ _ _) u = refl

  at-face : ∀ {V a b c} {p : String V a c} {q : String V a b} {h} →
            FaceOf p q h → ∀ u → label p u ≡ label q u
  at-face (skip {a = a} f p) u = sym (through {a = a} f p u)
  at-face (stop _ _) u = refl
  at-face (under {b = b} f r e) u = cong (choose (read r u) b) (at-face e u)

  at-probe : ∀ (σ : V → Dim W) (p : String V a b) u →
             label (rename σ p) u ≡ label p (pull-vertex σ u)
  at-probe σ (last _) u = refl
  at-probe σ (more {y = y} f r p) u =
    cong₂ (λ s t → choose s y t) (read-after σ r u) (at-probe σ p u)

  later : (p : String V a b) → a ≡ true → ∀ u → label p u ≡ true
  later {b = false} p refl u = abort (whole p)
  later {b = true} (last f) refl u = refl
  later (more {y = false} () r p) refl u
  later (more {y = true} f r p) refl u with read r u
  ... | false = later p refl u
  ... | true = refl

  prior : (p : String V a b) → b ≡ false → ∀ u → label p u ≡ false
  prior (last _) refl u = refl
  prior (more {y = true} f r p) refl u = abort (whole p)
  prior (more {y = false} f r p) refl u with read r u
  ... | false = prior p refl u
  ... | true = refl

  module Data (U : Set) where
    open Chains.Over walking U
    module D = Resolve R B U

    mark : ∀ a → D.Code a
    fst (fst (mark a) d) u v = label (steps d) u ⊕ label (steps d) v
    fst (snd (fst (mark a) d)) u v w = cancel (label (steps d) u) (label (steps d) v) (label (steps d) w)
    snd (snd (fst (mark a) d)) p u v = cong₂ _⊕_ (prior (steps d) p u) (prior (steps d) p v)
    snd (mark a) d _ (probe .d σ) = ext λ u v →
      sym (cong₂ _⊕_ (at-probe σ (steps d) u) (at-probe σ (steps d) v))
    snd (mark a) _ _ (side ρ h e) = ext λ u v → cong₂ _⊕_ (at-face e u) (at-face e v)

    blank : ∀ a → D.Code a
    fst (fst (blank a) d) u v = false
    fst (snd (fst (blank a) d)) u v w = refl
    snd (snd (fst (blank a) d)) p u v = refl
    snd (blank a) d _ (probe .d σ) = ext λ u v → refl
    snd (blank a) _ _ (side ρ h e) = ext λ u v → refl

    marked : ∀ {a b} (f : a ≤ b) → D.restrict {a} {b} f (mark a) ≡ mark b
    marked {a} {b} f = D.E.ext b {D.restrict {a} {b} f (mark a)} {mark b} λ d →
      ext λ u v → cong₂ _⊕_ (through {a = a} f (steps d) u) (through {a = a} f (steps d) v)

    unmarked : ∀ {a b} (f : a ≤ b) → D.restrict {a} {b} f (blank a) ≡ blank b
    unmarked {a} {b} f = D.E.ext b {D.restrict {a} {b} f (blank a)} {blank b} λ d → ext λ u v → refl

    merged-at : mark true ≡ blank true
    merged-at = D.E.ext true {mark true} {blank true} λ d →
      ext λ u v → cong₂ _⊕_ (later (steps d) refl u) (later (steps d) refl v)

  -- Two paths must vary together at their shared destination.
  -- A square with fixed old ends cannot change just one parity.
  module Square where
    open Data ⊤
    open Chains.Over walking ⊤
    open D using (Code; restrict)

    edge : Code false → Bool → Bool
    edge g s = fst (fst g (cell ⊤ (λ _ → end s) true
      (more {y = false} tt (var tt) (last tt)))) (λ _ → false) (λ _ → true)

    corner : Bool → Bool → Vertices Bool
    corner i j false = i
    corner i j true = j

    wide : Cell false
    wide = cell Bool (λ _ → var false) true (more {y = false} tt (var true) (last tt))

    square : Code false → Labels Bool
    square g = fst (fst g wide)

    vertical : ∀ g s → square g (corner s false) (corner s true) ≡ edge g s
    vertical g s = trans (cong₂ (square g) (at-v false) (at-v true))
      (cong (λ z → fst z (λ _ → false) (λ _ → true)) (snd g _ _ (probe wide σ)))
      where
        σ : Bool → Dim ⊤
        σ false = end s
        σ true = var tt
        at-v : ∀ t → corner s t ≡ pull-vertex σ (λ _ → t)
        at-v t = funext λ { false → refl ; true → refl }

    bottom : Code true → Bool
    bottom g = fst (fst g (cell ⊤ var true (last tt))) (λ _ → false) (λ _ → true)

    horizontal : ∀ g s → square g (corner false s) (corner true s) ≡
      choose s false (bottom (restrict {false} {true} tt g))
    horizontal g s = trans (cong₂ (square g) (at-h false) (at-h true))
      (trans (cong (λ z → fst z (λ _ → false) (λ _ → true))
      (snd g _ _ (probe wide σ))) (boundary s))
      where
        σ : Bool → Dim ⊤
        σ false = var tt
        σ true = end s
        at-h : ∀ t → corner t s ≡ pull-vertex σ (λ _ → t)
        at-h t = funext λ { false → refl ; true → refl }
        boundary : ∀ t → fst (fst g (cell ⊤ var true (more {y = false} tt (end t) (last tt))))
                   (λ _ → false) (λ _ → true) ≡ choose t false (bottom (restrict {false} {true} tt g))
        boundary false = cong (λ z → fst z (λ _ → false) (λ _ → true))
          (snd g _ _ (side var _ (skip {a = false} {b = false} {z = true} tt (last tt))))
        boundary true = trans (cong (λ z → fst z (λ _ → false) (λ _ → true))
          (snd g _ _ (side var _ (stop {a = false} {b = false} {z = true} tt (last tt)))))
          (snd (snd (fst g (vertex false))) refl _ _)

    invariant : ∀ g → edge g false ⊕ false ≡ bottom (restrict {false} {true} tt g) ⊕ edge g true
    invariant g =
      trans (sym (cong₂ _⊕_ (vertical g false) (horizontal g true)))
        (trans (tri (corner false false) (corner false true) (corner true true))
          (trans (sym (tri (corner false false) (corner true false) (corner true true)))
                 (cong₂ _⊕_ (horizontal g false) (vertical g true))))
      where tri = fst (snd (fst g wide))

    impossible : ∀ p q → restrict {false} {true} tt p ≡ restrict {false} {true} tt q →
      edge p false ≡ edge (blank false) false → edge q false ≡ edge (blank false) false →
      edge p true ≡ edge (mark false) true → edge q true ≡ edge (blank false) true → ⊥
    impossible p q same e f h k =
      contradiction (bottom (restrict {false} {true} tt p))
        (trans (sym (cong (_⊕ false) e)) (trans (invariant p) (cong (bottom (restrict {false} {true} tt p) ⊕_) h)))
        (trans (sym (cong (_⊕ false) f)) (trans (invariant q) (cong₂ _⊕_ (cong bottom (sym same)) k)))
      where
        contradiction : ∀ b → false ≡ b ⊕ true → false ≡ b ⊕ false → ⊥
        contradiction false ()
        contradiction true _ ()

  -- Run the general theorem on the actual domain without generators.
  module Test where
    open Data ⊤
    open Model R ∅ empty using (done; delay; request)
    D₀ = transport domain at-zero
    module G = Build R ∅ empty D₀ phase B ⊤ using (payload; module G; module T; module P; module Π; module K)
    open Cartesian.Context.Over D₀

    pure : Filling G.payload
    answer pure b a h _ = cap (at-point b a h)
    at-base pure b a h = refl
    moves pure b f h k e = cap-res b f h k
    at-side pure {J} {r} {φ} b a h t p =
      trans (sym (trans (side (start r w)) (attach (at-point b a h) p))) (side t)
      where
        w = cube a
        module W = Fresh R (laws domain at-zero) a
        z = var (bound tt)
        h′ = keep-in J W.up h
        p′ = extend φ w p
        larger = wall (at-point b W.b h′) z p′
        action : state at-zero (fresh w) ≤ state at-zero w → D.Code (state at-zero w)
        action f = D.restrict {state at-zero (fresh w)} {state at-zero w} f larger
        side : ∀ u → action (advance at-zero (use {w = w} t)) ≡ wall (at-point b a h) u p
        side u = trans (cong action (unique {state at-zero (fresh w)} {state at-zero w}
                       (advance at-zero (use {w = w} t)) (advance at-zero (use {w = w} u))))
                       (side-res b (W.down u) h′ h {z} refl p′ p)

    stable : Compare.Preserved D₀ D₀ stay G.G.unchanged pure pure
    stable m a h refl = Compare.bottom m a h
    module K = G.K pure stable

    delta : ⊤ → Dim ⊤
    delta _ = end false
    module Sub = K.Reindex delta
    module Q = Cartesian.Context.Over Sub.Pδ.D′
    module N = Compare Sub.Pδ.D′ Sub.Pδ.D′ stay
    module Cross = Compare D₀ Sub.Pδ.D′ Sub.Pδ.σ
    new : Q.Filling Sub.F.B′
    Q.answer new b a h _ = cap (Q.at-point b a h)
    Q.at-base new b a h = refl
    Q.moves new b f h k e = Q.cap-res b f h k
    Q.at-side new {J} {r} {φ} b a h t p =
      trans (sym (trans (side (start r w)) (attach (Q.at-point b a h) p))) (side t)
      where
        w = cube a
        module W = Fresh R Sub.F.law′ a
        z = var (bound tt)
        h′ = keep-in J W.up h
        p′ = extend φ w p
        larger = wall (Q.at-point b W.b h′) z p′
        side : ∀ u → D.restrict {true} {true} tt larger ≡ wall (Q.at-point b a h) u p
        side u = Q.side-res b (W.down u) h′ h {z} refl p′ p

    stable′ : N.Preserved Sub.F.New.unchanged new new
    stable′ m a h refl = N.bottom m a h
    agrees : Cross.Preserved Sub.F.payload pure new
    agrees {r = end _} m a h refl = Cross.bottom m a h
    agrees {r = var _} m a h refl = Cross.bottom m a h
    module Again = Sub.Again new stable′ agrees using (substitute)
    open Again public using (substitute)

    select : Bool → ∀ a → Args a → D.Code a
    select false a _ = blank a
    select true false false = mark false
    select true false true = blank false
    select true true _ = blank true

    valid : ∀ s {a b} (h : a ≤ b) x →
            D.restrict {a} {b} h (select s a x) ≡ select s b (act domain h x)
    valid false {a} {b} h x = unmarked {a} {b} h
    valid true {false} {false} h false = marked {false} {false} h
    valid true {false} {false} h true = unmarked {false} {false} h
    valid true {false} {true} h false = trans (marked {false} {true} h) merged-at
    valid true {false} {true} h true = unmarked {false} {true} h
    valid true {true} {true} h x = unmarked {true} {true} h

    same-values : ∀ a x → D.value (select false a x) ≡ D.value (select true a x)
    same-values false false = ext λ u v → refl
    same-values false true = refl
    same-values true _ = refl

    module T = G.T
    program : Bool → Operation T.computation
    T.observe (run (program s) w t x) zero = cut
    T.observe (run (program s) w t x) (suc n) = done , λ _ → select s (state at-zero w) x
    T.truncate (run (program s) w t x) zero = refl
    T.truncate (run (program s) w t x) (suc n) = refl
    runs (program s) {w} {v} f e {x} refl = T.Equality.ext λ where
      zero → refl
      (suc _) → cong (λ b → done , λ _ → b)
        (valid s {state at-zero w} {state at-zero v} (advance at-zero f) x)

    private
      r : Dim ⊤
      r = end false
      bit : ∀ t → T.View 1 generic t false → Bool
      bit t (done , k) = Square.edge (k tt) false
      bit t (delay , _) = false
      bit t (request () , _)

      inspect : ∀ t → El G.Π.functions generic t → Bool
      inspect t g = bit t (T.observe (G.P.call generic t g false) 1)

    box-for : Bool → Tube G.Π.functions (end false) (surface (const false))
    box-for s = Operations.empty-tube K.whole
      (λ w → G.P.abstract-op (program s) w (end false))
      (λ f → G.P.restrict-op (program s) f refl)

    -- A fresh dimension compares the actual fills at every target
    -- to their cap. This observes a return, never executes a program.
    module Filled (s : Bool) where
      result = K.whole (box-for s)
      z : Coord (fresh (generic {X = ⊤}))
      z = var (bound tt)
      big = fill result (fresh generic) z
      answer-at = G.P.call (fresh generic) z big false

      test : ∀ t → inspect t (fill result generic t) ≡
              bit t (push (T.stage 1) (use t) {z} refl {false} refl (T.observe answer-at 1))
      test t = sym (cong (λ v → bit t (T.observe v 1))
        (trans (G.P.commutes (use t) {z} refl big {false} refl)
               (cong (λ g → G.P.call generic t g false) (natural result (use t) {z} refl))))

      constant : ∀ t (d : T.View 1 (fresh generic) z false) →
                 bit t (push (T.stage 1) (use t) {z} refl {false} refl d) ≡
                 bit r (push (T.stage 1) (use r) {z} refl {false} refl d)
      constant t (done , k) = refl
      constant t (delay , _) = refl
      constant t (request () , _)

      retained : ∀ t → inspect t (fill result generic t) ≡ bit r (T.observe (run (program s) generic r false) 1)
      retained t = trans (test t)
        (trans (constant t (T.observe answer-at 1)) (trans (sym (test r))
          (trans (cong (inspect r) (same result generic))
                 (cong (λ v → bit r (T.observe v 1)) (G.P.current (program s) generic r false)))))

    distinct : ∀ t → fill (Filled.result false) generic t ≡ fill (Filled.result true) generic t → ⊥
    distinct t e = different (trans (sym (Filled.retained false t))
      (trans (cong (inspect t) e) (Filled.retained true t)))
      where
        different : false ≡ true → ⊥
        different ()
